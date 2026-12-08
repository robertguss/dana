import hashlib
import hmac
import sys


if __name__ == "__main__":
    key = sys.argv[1].encode()
    if len(key) < 32:
        raise ValueError("short fixture key")
    print(hmac.new(key, sys.stdin.buffer.read(), hashlib.sha256).hexdigest())
