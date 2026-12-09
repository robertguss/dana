from pathlib import Path
import hashlib
import io
import re
import tokenize
import tomllib

FFI_ALLOWLIST = {
    Path("crates/dana-exec/src/ffi/sqlite.rs"),
    Path("crates/dana-exec/src/ffi/zlib.rs"),
    Path("crates/dana-exec/src/ffi/zstd.rs"),
    Path("crates/dana-exec/src/ffi/crypto.rs"),
    Path("crates/dana-exec/src/ffi/tls.rs"),
}

MOD_TREE_ROOTS = {
    Path("crates/dana-exec/src/lib.rs"),
    Path("crates/dana-exec/src/ffi/mod.rs"),
}

if Path("build.rs").exists() or Path("src").exists():
    raise SystemExit("Legacy root build.rs or src/ directory must not exist after workspace split")

if Path("crates/dana-core/build.rs").exists():
    raise SystemExit("crates/dana-core must not have a build.rs")

for required in [
    Path("crates/dana-core/src/lib.rs"),
    Path("crates/dana-exec/build.rs"),
    *MOD_TREE_ROOTS,
    *FFI_ALLOWLIST,
]:
    if not required.is_file():
        raise SystemExit(f"Missing required workspace file: {required}")

rust = sorted([*Path("crates").rglob("*.rs"), *Path("tests").rglob("*.rs")])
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

for root_dir in [Path("tests"), Path("eval"), Path("grammar"), Path("crates")]:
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

for path in [
    Path("Cargo.toml"),
    Path("crates/dana-core/Cargo.toml"),
    Path("crates/dana-exec/Cargo.toml"),
    Path("formal/lakefile.toml"),
    Path("Makefile"),
    Path(".github/workflows/ci.yml"),
]:
    if re.search(r"(^|\s)#", path.read_text()):
        raise SystemExit(f"Review comment in {path}")


def collect_deps(manifest: dict, sections: tuple[str, ...]) -> dict[str, object]:
    found: dict[str, object] = {}
    for section in sections:
        deps = manifest.get(section)
        if isinstance(deps, dict):
            found.update(deps)
    for target_cfg in manifest.get("target", {}).values():
        if isinstance(target_cfg, dict):
            for section in sections:
                deps = target_cfg.get(section)
                if isinstance(deps, dict):
                    found.update(deps)
    return found


root_toml = tomllib.loads(Path("Cargo.toml").read_text())
if "package" in root_toml:
    raise SystemExit("Root Cargo.toml must be a virtual workspace manifest")
ws_members = root_toml.get("workspace", {}).get("members", [])
if ws_members != ["crates/dana-core", "crates/dana-exec"]:
    raise SystemExit(f"Unexpected workspace members in Cargo.toml: {ws_members}")
if collect_deps(root_toml.get("workspace", {}), ("dependencies",)):
    raise SystemExit("Workspace dependencies table must stay empty unless vetted")

core_toml = tomllib.loads(Path("crates/dana-core/Cargo.toml").read_text())
if collect_deps(core_toml, ("dependencies", "dev-dependencies", "build-dependencies")):
    raise SystemExit("External Rust crate forbidden in crates/dana-core/Cargo.toml")

exec_toml = tomllib.loads(Path("crates/dana-exec/Cargo.toml").read_text())
exec_runtime_deps = {
    k: v
    for k, v in collect_deps(exec_toml, ("dependencies", "build-dependencies")).items()
    if k != "dana-core"
}
exec_dev_deps = collect_deps(exec_toml, ("dev-dependencies",))
if exec_runtime_deps:
    if not (Path("supply-chain/config.toml").is_file() and Path("supply-chain/audits.toml").is_file()):
        raise SystemExit(
            f"Runtime/build dependencies in crates/dana-exec require cargo-vet supply-chain/: {sorted(exec_runtime_deps)}"
        )

cargo_lock = tomllib.loads(Path("Cargo.lock").read_text())
lock_pkgs = cargo_lock.get("package", [])
by_name = {pkg.get("name"): pkg for pkg in lock_pkgs}
core_pkg = by_name.get("dana-core")
exec_pkg = by_name.get("dana-exec")
if core_pkg is None or core_pkg.get("dependencies"):
    raise SystemExit("dana-core must have strictly zero dependencies in Cargo.lock")
if exec_pkg is None:
    raise SystemExit("Missing dana-exec package in Cargo.lock")
if not exec_runtime_deps and not exec_dev_deps:
    if set(by_name) != {"dana-core", "dana-exec"} or len(lock_pkgs) != 2:
        raise SystemExit("Unexpected external crates in Cargo.lock")
    if exec_pkg.get("dependencies") != ["dana-core"]:
        raise SystemExit("Unexpected dana-exec dependencies in Cargo.lock")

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
