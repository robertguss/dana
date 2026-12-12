import fcntl
from http.client import HTTPSConnection
import json
import os
from pathlib import Path
import sys
import time


def pace(root):
    start = time.monotonic()
    with (root / "pace").open("a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        lock.seek(0)
        time.sleep(max(0, float(lock.read() or 0) + 3.15 - time.monotonic()))
        lock.seek(0)
        lock.truncate()
        lock.write(str(time.monotonic()))
    return int((time.monotonic() - start) * 1000)


def complete(request):
    model = request["model"]
    if not model.endswith(":free"):
        raise ValueError("Expected a free model")
    request["provider"] = dict(max_price=dict(prompt=0, completion=0, request=0))
    root = Path(__file__).resolve().parent
    queue_ms = pace(root)
    connection = HTTPSConnection("openrouter.ai", timeout=590)
    try:
        connection.request(
            "POST", "/api/v1/chat/completions", body=json.dumps(request),
            headers={"Authorization": "Bearer " + os.environ["DANA_EVAL_API_KEY"],
                     "Content-Type": "application/json"},
        )
        response = connection.getresponse()
        with (root / "http.log").open("a") as log:
            print(time.strftime("%H:%M:%S", time.gmtime()), model, response.status, file=log)
        if response.status != 200:
            raise ValueError("Unavailable route")
        data = json.load(response)
    finally:
        connection.close()
    usage = data["usage"]
    if usage["cost"] != 0 or data["model"] != model:
        raise ValueError("Unexpected pricing or route")
    choice = data["choices"][0]
    return dict(text=choice["message"].get("content") or "", finish_reason=choice["finish_reason"],
                input_tokens=usage["prompt_tokens"], output_tokens=usage["completion_tokens"],
                cost_microusd=0, queue_ms=queue_ms)


if __name__ == "__main__":
    json.dump(complete(json.load(sys.stdin)), sys.stdout)
