from pathlib import Path
import hashlib
import io
import re
import tokenize
import tomllib

FFI_ALLOWLIST = {
    Path("src/ffi/sqlite.rs"),
    Path("src/ffi/zlib.rs"),
    Path("src/ffi/zstd.rs"),
    Path("src/ffi/crypto.rs"),
    Path("src/ffi/tls.rs"),
}

MOD_TREE_ROOTS = {
    Path("src/lib.rs"),
    Path("src/ffi/mod.rs"),
}

rust = sorted([Path("build.rs"), *Path("src").rglob("*.rs"), *Path("tests").rglob("*.rs")])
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
            if path in FFI_ALLOWLIST:
                if not source.startswith("#![expect(\n    unsafe_code,"):
                    raise SystemExit(f"Allowlisted FFI file missing #![expect(unsafe_code, ...)]: {path}")
                if len(re.findall(r"#!?\[expect\b", source)) != 1:
                    raise SystemExit(f"Extra #[expect] attribute in {path}")
            elif path in MOD_TREE_ROOTS:
                if not source.startswith("#![deny(unsafe_code)]"):
                    raise SystemExit(f"Module root must start with #![deny(unsafe_code)]: {path}")
                if re.search(r"\b(fn|struct|enum|impl|trait|static|const)\b", source):
                    raise SystemExit(f"Module root must declare modules/re-exports only: {path}")
                if re.search(r"\bunsafe\b", source):
                    raise SystemExit(f"Unexpected unsafe token in {path}")
                if re.search(r"#!?\[expect\b", source):
                    raise SystemExit(f"Unexpected #[expect] attribute in {path}")
            else:
                if not source.startswith("#![forbid(unsafe_code)]"):
                    raise SystemExit(f"Missing unsafe prohibition in {path}")
                if re.search(r"#!?\[expect\b", source):
                    raise SystemExit(f"Unexpected #[expect] attribute in {path}")
            tokens = re.finditer(r'r(#*)".*?"\1|"(?:\\.|[^"\\])*"|//|/\*', source, re.S)
            if any(m[0] in {"//", "/*"} for m in tokens):
                raise SystemExit(f"Review comment in {path}")
        elif re.search(r"--|/-", source):
            raise SystemExit(f"Review comment in {path}")
    print(language, total)

for root_dir in [Path("tests"), Path("eval"), Path("grammar")]:
    if not root_dir.is_dir():
        raise SystemExit(f"Missing required directory: {root_dir}")
    for path in sorted(root_dir.rglob("*.py")):
        source = path.read_text()
        if len(source.splitlines()) > 800:
            raise SystemExit(f"Too many lines in {path}")
        tokens = tokenize.generate_tokens(io.StringIO(source).readline)
        if any(t.type == tokenize.COMMENT for t in tokens):
            raise SystemExit(f"Review comment in {path}")

for path in sorted(Path("grammar").glob("*")):
    if path.is_file() and path.suffix in {".c", ".h", ".y"}:
        source = path.read_text()
        if len(source.splitlines()) > 800:
            raise SystemExit(f"Too many lines in {path}")
        tokens = re.finditer(r'"(?:\\.|[^"\\])*"|//|/\*', source, re.S)
        if any(m[0] in {"//", "/*"} for m in tokens):
            raise SystemExit(f"Review comment in {path}")

for path in [Path("Cargo.toml"), Path("formal/lakefile.toml"), Path("Makefile"), Path(".github/workflows/ci.yml")]:
    if re.search(r"(^|\s)#", path.read_text()):
        raise SystemExit(f"Review comment in {path}")

cargo_toml = tomllib.loads(Path("Cargo.toml").read_text())
for section in ("dependencies", "dev-dependencies", "build-dependencies"):
    if cargo_toml.get(section):
        raise SystemExit(f"External Rust crate forbidden in Cargo.toml [{section}]")
for target_cfg in cargo_toml.get("target", {}).values():
    if isinstance(target_cfg, dict):
        for section in ("dependencies", "dev-dependencies", "build-dependencies"):
            if target_cfg.get(section):
                raise SystemExit(f"External Rust crate forbidden in Cargo.toml target [{section}]")

cargo_lock = tomllib.loads(Path("Cargo.lock").read_text())
lock_pkgs = cargo_lock.get("package", [])
if len(lock_pkgs) != 1 or lock_pkgs[0].get("name") != "dana" or lock_pkgs[0].get("dependencies"):
    raise SystemExit("External Rust crate forbidden in Cargo.lock")

sums_path = Path("third_party/sqlite/SHA256SUMS")
if not sums_path.is_file():
    raise SystemExit("Missing third_party/sqlite/SHA256SUMS")
expected = {}
for line in sums_path.read_text().splitlines():
    stripped = line.strip()
    if not stripped:
        continue
    digest, name = stripped.split()
    expected[name] = digest.lower()
for name in ["sqlite3.c", "sqlite3.h"]:
    if name not in expected:
        raise SystemExit(f"Missing {name} in {sums_path}")
    actual = hashlib.sha256(Path("third_party/sqlite", name).read_bytes()).hexdigest()
    if actual != expected[name]:
        raise SystemExit(f"SHA-256 mismatch for third_party/sqlite/{name}")

print("Source size, FFI boundary, zero-crate, SHA-256, and comment checks passed")
