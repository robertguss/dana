from pathlib import Path
import io
import re
import tokenize

rust = sorted([*Path("src").rglob("*.rs"), *Path("tests").rglob("*.rs")])
lean = sorted(p for p in Path("formal").rglob("*.lean") if ".lake" not in p.parts)
for language, paths in [("Rust", rust), ("Lean", lean)]:
    total = 0
    for path in paths:
        source = path.read_text()
        lines = len(source.splitlines())
        print(lines, path)
        total += lines
        if lines > 800:
            raise SystemExit(f"Too many lines in {path}")
        if language == "Rust":
            if not source.startswith("#![forbid(unsafe_code)]"):
                raise SystemExit(f"Missing unsafe prohibition in {path}")
            tokens = re.finditer(r'r(#+)".*?"\1|"(?:\\.|[^"\\])*"|//|/\*', source, re.S)
            if any(m[0] in {"//", "/*"} for m in tokens):
                raise SystemExit(f"Review comment in {path}")
        elif re.search(r"--|/-", source):
            raise SystemExit(f"Review comment in {path}")
    print(language, total)
for path in Path("tests").rglob("*.py"):
    tokens = tokenize.generate_tokens(io.StringIO(path.read_text()).readline)
    if any(t.type == tokenize.COMMENT for t in tokens):
        raise SystemExit(f"Review comment in {path}")
for path in [Path("Cargo.toml"), Path("formal/lakefile.toml"), Path("Makefile"), Path(".github/workflows/ci.yml")]:
    if re.search(r"(^|\s)#", path.read_text()):
        raise SystemExit(f"Review comment in {path}")
print("Source size and comment checks passed")
