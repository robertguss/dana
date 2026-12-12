from http.client import HTTPSConnection
import json
import os
import sys
from urllib.parse import urlsplit


def complete(request):
    url = urlsplit(os.environ["DANA_EVAL_CHAT_URL"])
    if url.scheme != "https" or not url.hostname or url.username or url.password or url.fragment:
        raise ValueError("Expected an HTTPS chat endpoint")
    headers = {"Content-Type": "application/json"}
    if key := os.environ.get("DANA_EVAL_API_KEY"):
        headers["Authorization"] = "Bearer " + key
    connection = HTTPSConnection(url.hostname, url.port)
    try:
        path = url.path or "/"
        if url.query:
            path += "?" + url.query
        connection.request("POST", path, body=json.dumps(request), headers=headers)
        response = connection.getresponse()
        if response.status != 200:
            raise ValueError("Chat request failed")
        data = json.load(response)
        usage = data.get("usage") or {}
        choice = data["choices"][0]
        reply = dict(text=choice["message"].get("content"),
                     input_tokens=usage.get("prompt_tokens"),
                     output_tokens=usage.get("completion_tokens"))
        if choice.get("finish_reason") == "length" and not reply["text"]:
            reply.update(text="", finish_reason="length")
        return reply
    finally:
        connection.close()


if __name__ == "__main__":
    json.dump(complete(json.load(sys.stdin)), sys.stdout)
