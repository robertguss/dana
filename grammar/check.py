import re
import subprocess
from pathlib import Path


def check(name, data, expected=0):
    result = subprocess.run(["build/grammar/parse"], input=data, capture_output=True)
    if result.returncode != expected:
        raise SystemExit(f"{name}: expected {expected}, got {result.returncode}: {result.stderr!r}")


def files(folder, expected):
    paths = sorted(Path(folder).glob("*.dana"))
    if not paths:
        raise SystemExit(f"empty suite: {folder}")
    for path in paths:
        check(path, path.read_bytes(), expected)
    return len(paths)


def snippets(path):
    lines = Path(path).read_text(encoding="utf8").split("\n")
    count = 0
    for i, line in enumerate(lines):
        match = re.match(r"^[\s>]*(`{3,}|~{3,})\s*dana(?:\s|$)", line, re.I)
        if not match:
            continue
        fence = match[1]
        for j in range(i + 1, len(lines)):
            if re.fullmatch(r"\s*" + fence[0] + "{" + str(len(fence)) + r",}\s*", lines[j]):
                break
        else:
            raise SystemExit(f"{path}:{i+1}: unclosed fence")
        check(f"{path}:{i+1}", "\n".join(lines[i+1:j]).encode())
        count += 1
    if not count:
        raise SystemExit(f"{path}: missing Dana snippets")
    return count


examples = files("examples", 0)
good = files("grammar/tests/good", 0)
docs = sum(snippets(p) for p in ("README.md", "docs/REFERENCE.md"))
bad = files("grammar/tests/bad", 1)
invalid = [bytes([c]) for c in range(32) if c not in (9, 10, 13)]
invalid += [b"\x7f", b"\x80", b"\xc0\xaf", b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xe2\x82"]
invalid += [
    chr(c).encode()
    for c in (
        0x85, 0xAD, 0x34F, 0x61C, 0x115F, 0x17B4, 0x180B, 0x200B, 0x200D,
        0x2028, 0x202E, 0x2060, 0x2066, 0x3164, 0xFE00, 0xFEFF, 0xFFA0,
        0xFFF0, 0x1BCA0, 0x1D173, 0xE0000,
    )
]
for value in invalid:
    check(repr(value), b'source x = file("a' + value + b'b") as A', 1)
check("raw-tab-in-string", b'fn f() -> Text { "a\tb" }', 1)
print(f"0 conflicts | {examples} examples | {good} good tests | {docs} doc snippets | "
      f"{bad} bad tests rejected | {len(invalid) + 1} invalid byte sequences rejected")
