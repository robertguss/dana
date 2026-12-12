from pathlib import Path
import hashlib
import io
import re
import subprocess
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

RUST_LIT_OR_COMMENT = re.compile(
    r"""r(#*)".*?"\1|"(?:\\.|[^"\\])*"|'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]+\}|.)|[^'\\])'|//|/\*""",
    re.S,
)
C_LIT_OR_COMMENT = re.compile(
    r"""(?:"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])'|//|/\*)""",
    re.S,
)


def strip_rust_literals(source: str) -> str:
    return RUST_LIT_OR_COMMENT.sub(
        lambda m: m[0] if m[0] in {"//", "/*"} else '""',
        source,
    )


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
            tokens = RUST_LIT_OR_COMMENT.finditer(source)
            if any(m[0] in {"//", "/*"} for m in tokens):
                raise SystemExit(f"Review comment in {path}")
            compact = re.sub(r"\s+", "", strip_rust_literals(source))
            expect_attrs = re.findall(r"#!?\[expect\b", compact)
            allow_attrs = re.findall(r"#!?\[allow\b", compact)
            cfg_lint_attrs = re.findall(
                r"#!?\[cfg_attr\([^]]*\b(?:expect|allow|unsafe_code)\b",
                compact,
            )
            if allow_attrs:
                raise SystemExit(f"Forbidden #[allow] attribute in {path}")
            if cfg_lint_attrs:
                raise SystemExit(f"Forbidden #[cfg_attr] lint/unsafe override in {path}")
            if path in FFI_ALLOWLIST:
                if not source.startswith("#![expect(\n    unsafe_code,"):
                    raise SystemExit(f"Allowlisted FFI file missing #![expect(unsafe_code, ...)]: {path}")
                if len(expect_attrs) != 1:
                    raise SystemExit(f"Extra #[expect] attribute in {path}")
            elif path in MOD_TREE_ROOTS:
                if not source.startswith("#![deny(unsafe_code)]"):
                    raise SystemExit(f"Module root must start with #![deny(unsafe_code)]: {path}")
                if re.search(r"\b(fn|struct|enum|impl|trait|static|const)\b", source):
                    raise SystemExit(f"Module root must declare modules/re-exports only: {path}")
                if re.search(r"\bunsafe\b", source):
                    raise SystemExit(f"Unexpected unsafe token in {path}")
                if expect_attrs:
                    raise SystemExit(f"Unexpected #[expect] attribute in {path}")
            else:
                if not source.startswith("#![forbid(unsafe_code)]"):
                    raise SystemExit(f"Missing unsafe prohibition in {path}")
                if expect_attrs:
                    raise SystemExit(f"Unexpected #[expect] attribute in {path}")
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
        tokens = C_LIT_OR_COMMENT.finditer(source)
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

ws_lints = root_toml.get("workspace", {}).get("lints", {})
expected_rust_lints = {
    "unsafe_code": "deny",
    "unsafe_op_in_unsafe_fn": "deny",
}
expected_clippy_lints = {
    "unwrap_used": "deny",
    "expect_used": "deny",
    "panic": "deny",
    "todo": "deny",
    "unimplemented": "deny",
    "dbg_macro": "deny",
    "allow_attributes": "deny",
}
rust_lints = ws_lints.get("rust", {})
clippy_lints = ws_lints.get("clippy", {})
for k, v in expected_rust_lints.items():
    if rust_lints.get(k) != v:
        raise SystemExit(f"Missing or weakened [workspace.lints.rust] {k} = {v!r}")
for k, v in expected_clippy_lints.items():
    if clippy_lints.get(k) != v:
        raise SystemExit(f"Missing or weakened [workspace.lints.clippy] {k} = {v!r}")

core_toml = tomllib.loads(Path("crates/dana-core/Cargo.toml").read_text())
if collect_deps(core_toml, ("dependencies", "dev-dependencies", "build-dependencies")):
    raise SystemExit("External Rust crate forbidden in crates/dana-core/Cargo.toml")

exec_toml = tomllib.loads(Path("crates/dana-exec/Cargo.toml").read_text())
for manifest_name, manifest in [
    ("Cargo.toml", root_toml),
    ("crates/dana-core/Cargo.toml", core_toml),
    ("crates/dana-exec/Cargo.toml", exec_toml),
]:
    if "patch" in manifest or "replace" in manifest:
        raise SystemExit(f"Forbidden [patch] or [replace] section in {manifest_name}")
for crate_name, manifest in [
    ("crates/dana-core/Cargo.toml", core_toml),
    ("crates/dana-exec/Cargo.toml", exec_toml),
]:
    if manifest.get("lints") != {"workspace": True}:
        raise SystemExit(f"{crate_name} must inherit [lints] workspace = true")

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
    vet_res = subprocess.run(["cargo", "vet", "--locked"], check=False)
    if vet_res.returncode != 0:
        raise SystemExit("cargo vet --locked failed for crates/dana-exec runtime dependencies")

cargo_lock = tomllib.loads(Path("Cargo.lock").read_text())
lock_pkgs = cargo_lock.get("package", [])
core_pkgs = [pkg for pkg in lock_pkgs if pkg.get("name") == "dana-core"]
exec_pkgs = [pkg for pkg in lock_pkgs if pkg.get("name") == "dana-exec"]
if len(core_pkgs) != 1 or core_pkgs[0].get("dependencies") or "source" in core_pkgs[0]:
    raise SystemExit("dana-core must have exactly one local entry with strictly zero dependencies in Cargo.lock")
if len(exec_pkgs) != 1 or "source" in exec_pkgs[0]:
    raise SystemExit("dana-exec must have exactly one local entry in Cargo.lock")
if not exec_runtime_deps and not exec_dev_deps:
    if len(lock_pkgs) != 2:
        raise SystemExit("Unexpected external crates in Cargo.lock")
    if exec_pkgs[0].get("dependencies") != ["dana-core"]:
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
