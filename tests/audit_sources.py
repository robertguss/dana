from pathlib import Path
import io
import re
import subprocess
import tokenize
import tomllib

if Path("build.rs").exists() or Path("src").exists():
    raise SystemExit("Legacy root build.rs or src/ directory must not exist after workspace split")

if Path("crates/dana-core/build.rs").exists() or Path("crates/dana-exec/build.rs").exists():
    raise SystemExit("Workspace crates must not have custom C build.rs scripts")

if Path("crates/dana-exec/src/ffi").exists() or Path("third_party/sqlite").exists():
    raise SystemExit("Legacy hand-rolled FFI or vendored SQLite amalgamation must not exist")

for required in [
    Path("crates/dana-core/src/lib.rs"),
    Path("crates/dana-exec/src/lib.rs"),
    Path("supply-chain/config.toml"),
    Path("supply-chain/audits.toml"),
    Path("supply-chain/imports.lock"),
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


def strip_rust_literals_preserve_lines(source: str) -> str:
    return RUST_LIT_OR_COMMENT.sub(
        lambda m: m[0] if m[0] in {"//", "/*"} else "\n" * m[0].count("\n"),
        source,
    )


RUST_FN_RE = re.compile(
    r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:const\s+)?(?:async\s+)?fn\s+(\w+)"
)
MAX_RUST_FN_LINES = 100


def check_rust_fn_lengths(path: Path, source: str) -> None:
    stripped_lines = strip_rust_literals_preserve_lines(source).splitlines()
    i = 0
    while i < len(stripped_lines):
        m = RUST_FN_RE.match(stripped_lines[i])
        if m:
            name = m.group(1)
            depth = 0
            started = False
            j = i
            while j < len(stripped_lines):
                for ch in stripped_lines[j]:
                    if ch == "{":
                        depth += 1
                        started = True
                    elif ch == "}":
                        depth -= 1
                if started and depth == 0:
                    break
                if not started and stripped_lines[j].rstrip().endswith(";"):
                    break
                j += 1
            fn_lines = j - i + 1
            if started and fn_lines > MAX_RUST_FN_LINES:
                raise SystemExit(
                    f"Function {name} in {path}:{i + 1} is {fn_lines} lines (limit {MAX_RUST_FN_LINES})"
                )
            i = j + 1
        else:
            i += 1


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
            if expect_attrs:
                allowed_tls_dep = (
                    path == Path("crates/dana-exec/src/db/postgres/tls.rs")
                    and len(expect_attrs) == 1
                    and "#[expect(deprecated," in compact
                )
                if not allowed_tls_dep:
                    raise SystemExit(f"Unexpected #[expect] attribute in {path}")
            if cfg_lint_attrs:
                raise SystemExit(f"Forbidden #[cfg_attr] lint/unsafe override in {path}")
            if not source.startswith("#![forbid(unsafe_code)]"):
                raise SystemExit(f"Missing unsafe prohibition in {path}")
            if str(path).startswith("crates/dana-core/src/"):
                stripped = strip_rust_literals(source)
                if re.search(r"\b(?:HashMap|HashSet)\b", stripped):
                    raise SystemExit(
                        f"Non-deterministic HashMap/HashSet forbidden in {path}; use BTreeMap/BTreeSet"
                    )
            if "/src/" in str(path):
                stripped = strip_rust_literals(source)
                if re.search(r"\b(?:debug_)?assert!\([^;\n]*&&", stripped):
                    raise SystemExit(
                        f"Compound assert!(a && b) forbidden in {path}; split into separate assertions"
                    )
                check_rust_fn_lengths(path, source)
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
    Path(".cargo/config.toml"),
    Path("crates/dana-core/Cargo.toml"),
    Path("crates/dana-exec/Cargo.toml"),
    Path("formal/lakefile.toml"),
    Path("Makefile"),
    Path(".github/workflows/ci.yml"),
    Path(".github/workflows/release.yml"),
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
if exec_runtime_deps:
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

print("Source size, zero-unsafe, zero-crate core, cargo-vet, and comment checks passed")
