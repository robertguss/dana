import hashlib
import hmac
import json
import sys
from urllib.parse import parse_qsl, urlsplit
import re


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON key")
    return obj


def reject_number(_):
    raise ValueError("nonfinite number")


def quoted(s):
    return '"' + ''.join(
        '\\' + c if c in '"\\' else f'\\u{ord(c):04x}' if ord(c) < 32 or ord(c) == 127 else c
        for c in s
    ) + '"'


def link_target(header):
    if header is None:
        return "(link ())"
    matches = re.fullmatch(r'<([^<>\s]+)>\s*;\s*rel=(?:"next"|next)', header)
    if not matches or re.search(r'%(?![0-9a-fA-F]{2})', matches[1]):
        raise ValueError("invalid Link")
    url = urlsplit(matches[1])
    if not url.hostname or url.username is not None or '#' in matches[1]:
        raise ValueError("invalid target")
    pairs = parse_qsl(url.query, keep_blank_values=True, strict_parsing=True, errors="strict")
    query = ' '.join(f'({quoted(k)} {quoted(v)})' for k, v in pairs)
    port = (443 if url.scheme == "https" else 80 if url.scheme == "http" else 0) if url.port is None else url.port
    return f'(link ((link-target {quoted(url.scheme)} {quoted(url.hostname)} {port} {quoted(url.path)} ({query}))))'


def frame(mode, raw):
    page = json.loads(raw, object_pairs_hook=unique, parse_constant=reject_number)
    body = page["body"] if mode == "link-header" else page
    if not isinstance(body["items"], list):
        raise ValueError("invalid items")
    records = []
    for item in body["items"]:
        if not isinstance(item, dict) or set(item) != {"id"}:
            records.append('(invalid "" "shape")')
        elif type(item["id"]) is not int or not -(2**63) <= item["id"] < 2**63:
            records.append('(invalid "id" "decode")')
        else:
            records.append(f'(row (((int false) {item["id"]})))')
    try:
        if mode == "single":
            meta = "stop"
        elif mode == "page-number" and type(body["more"]) is bool:
            meta = f'(has-more {str(body["more"]).lower()})'
        elif mode == "cursor" and (body["token"] is None or isinstance(body["token"], str)):
            token = "" if body["token"] is None else quoted(body["token"])
            meta = f'(cursor ({token}))'
        elif mode == "link-header":
            meta = link_target(page["link"])
        else:
            meta = "malformed-meta"
    except (KeyError, TypeError, ValueError):
        meta = "malformed-meta"
    return f'(page ({" ".join(records)}) {meta})'


if __name__ == "__main__":
    if sys.argv[1] == "mac":
        key = sys.argv[2].encode()
        if len(key) < 32:
            raise ValueError("short fixture key")
        print(hmac.new(key, sys.stdin.buffer.read(), hashlib.sha256).hexdigest())
    else:
        print(frame(sys.argv[1], sys.stdin.read()))
