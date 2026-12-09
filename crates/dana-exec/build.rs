#![forbid(unsafe_code)]
use std::collections::HashMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn main() {
    if let Err(err) = run() {
        eprintln!("dana build.rs error: {err}");
        std::process::exit(1);
    }
}

fn run() -> Result<(), String> {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=../../third_party/sqlite/sqlite3.c");
    println!("cargo:rerun-if-changed=../../third_party/sqlite/sqlite3.h");
    println!("cargo:rerun-if-changed=../../third_party/sqlite/SHA256SUMS");
    println!("cargo:rerun-if-env-changed=PKG_CONFIG_PATH");
    println!("cargo:rerun-if-env-changed=HOMEBREW_PREFIX");
    println!("cargo:rerun-if-env-changed=MACOSX_DEPLOYMENT_TARGET");

    link_system_lib(
        "zlib",
        &["z"],
        None,
        "/usr/include/zlib.h",
        "zlib1g-dev / zlib",
    );
    link_system_lib(
        "libzstd",
        &["zstd"],
        Some("zstd"),
        "/usr/include/zstd.h",
        "libzstd-dev / zstd",
    );
    compile_vendored_sqlite()?;
    link_system_lib(
        "openssl",
        &["ssl", "crypto"],
        Some("openssl@3"),
        "/usr/include/openssl/ssl.h",
        "libssl-dev / openssl@3",
    );
    Ok(())
}

fn target_tool(tool: &str, target: &str) -> Option<String> {
    let keys = [
        format!("{tool}_{target}"),
        format!("{tool}_{}", target.replace('-', "_")),
        tool.to_string(),
    ];
    for key in &keys {
        println!("cargo:rerun-if-env-changed={key}");
    }
    keys.iter().find_map(|key| std::env::var(key).ok())
}

fn macos_deployment_target(target: &str) -> Result<String, String> {
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let out = Command::new(rustc)
        .args(["--print", "deployment-target", "--target", target])
        .output()
        .map_err(|e| format!("failed to query rustc deployment target for {target}: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "rustc could not determine deployment target for {target}: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    String::from_utf8_lossy(&out.stdout)
        .trim()
        .strip_prefix("MACOSX_DEPLOYMENT_TARGET=")
        .filter(|version| !version.is_empty())
        .map(str::to_owned)
        .ok_or_else(|| format!("unexpected rustc deployment-target output for {target}"))
}

fn compile_vendored_sqlite() -> Result<(), String> {
    let manifest_dir = PathBuf::from(
        std::env::var_os("CARGO_MANIFEST_DIR")
            .ok_or_else(|| "CARGO_MANIFEST_DIR is not set".to_string())?,
    );
    let sqlite_dir = manifest_dir.join("../../third_party/sqlite");
    let sums_path = sqlite_dir.join("SHA256SUMS");
    let sums_text = fs::read_to_string(&sums_path)
        .map_err(|e| format!("failed to read `{}`: {e}", sums_path.display()))?;

    let mut expected: HashMap<String, String> = HashMap::new();
    for (line_no, raw_line) in sums_text.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        let mut parts = line.split_whitespace();
        let digest = parts.next().ok_or_else(|| {
            format!(
                "malformed line {} in `{}`",
                line_no + 1,
                sums_path.display()
            )
        })?;
        let filename = parts.next().ok_or_else(|| {
            format!(
                "malformed line {} in `{}`",
                line_no + 1,
                sums_path.display()
            )
        })?;
        if parts.next().is_some() || digest.len() != 64 {
            return Err(format!(
                "invalid SHA256SUMS entry on line {} in `{}`",
                line_no + 1,
                sums_path.display()
            ));
        }
        expected.insert(filename.to_string(), digest.to_ascii_lowercase());
    }

    for required in ["sqlite3.c", "sqlite3.h"] {
        let want = expected.get(required).ok_or_else(|| {
            format!(
                "`{}` missing required SHA-256 entry for `{required}`",
                sums_path.display()
            )
        })?;
        let file_path = sqlite_dir.join(required);
        let bytes = fs::read(&file_path)
            .map_err(|e| format!("failed to read `{}`: {e}", file_path.display()))?;
        let actual = sha256_hex(&bytes);
        if &actual != want {
            return Err(format!(
                "SHA-256 mismatch for `{}`: expected {want}, got {actual}",
                file_path.display()
            ));
        }
    }

    let out_dir =
        PathBuf::from(std::env::var_os("OUT_DIR").ok_or_else(|| "OUT_DIR is not set".to_string())?);
    let host = std::env::var("HOST").map_err(|_| "HOST is not set".to_string())?;
    let target = std::env::var("TARGET").map_err(|_| "TARGET is not set".to_string())?;
    let macos_arch = match target.as_str() {
        "aarch64-apple-darwin" => Some("arm64"),
        "x86_64-apple-darwin" => Some("x86_64"),
        _ => None,
    };
    let macos_to_macos = host.ends_with("-apple-darwin") && macos_arch.is_some();
    let cc = target_tool("CC", &target)
        .or_else(|| (host == target || macos_to_macos).then(|| "cc".to_string()))
        .ok_or_else(|| {
            format!(
                "set CC_{} to a C compiler for {target}",
                target.replace('-', "_")
            )
        })?;
    let ar = target_tool("AR", &target).unwrap_or_else(|| "ar".to_string());
    let deployment_target = if macos_arch.is_some() {
        macos_deployment_target(&target)?
    } else {
        String::new()
    };

    let include_flag = format!("-I{}", sqlite_dir.display());
    let mut c_flags = vec![
        "-c",
        "-O2",
        "-fPIC",
        "-DSQLITE_THREADSAFE=1",
        "-DSQLITE_ENABLE_MATH_FUNCTIONS",
        "-DSQLITE_ENABLE_FTS5",
        "-DSQLITE_ENABLE_RTREE",
        "-DSQLITE_OMIT_LOAD_EXTENSION",
        "-DSQLITE_OMIT_DEPRECATED",
        "-DSQLITE_DEFAULT_FOREIGN_KEYS=1",
        "-DSQLITE_DQS=0",
        "-DSQLITE_TRUSTED_SCHEMA=0",
        &include_flag,
    ];
    if host != target
        && let Some(arch) = macos_arch
    {
        c_flags.extend(["-arch", arch]);
    }
    let stamp_body = format!(
        "cc={cc}\nar={ar}\ntarget={target}\ndeployment_target={deployment_target}\nflags={}\n{sums_text}",
        c_flags.join(" ")
    );

    let obj_path = out_dir.join("sqlite3.o");
    let lib_path = out_dir.join("libdana_sqlite3.a");
    let stamp_path = out_dir.join("dana_sqlite3.stamp");

    let up_to_date = lib_path.is_file()
        && fs::read_to_string(&stamp_path).ok().as_deref() == Some(stamp_body.as_str());

    if !up_to_date {
        let mut compiler = Command::new(&cc);
        if !deployment_target.is_empty() {
            compiler.env("MACOSX_DEPLOYMENT_TARGET", &deployment_target);
        }
        let cc_out = compiler
            .args(c_flags)
            .arg("-o")
            .arg(&obj_path)
            .arg(sqlite_dir.join("sqlite3.c"))
            .output()
            .map_err(|e| format!("failed to invoke C compiler `{cc}`: {e}"))?;
        if !cc_out.status.success() {
            return Err(format!(
                "C compiler `{cc}` failed compiling sqlite3.c (status {}):\n{}",
                cc_out.status,
                String::from_utf8_lossy(&cc_out.stderr)
            ));
        }

        if lib_path.exists() {
            let _ = fs::remove_file(&lib_path);
        }
        let ar_out = Command::new(&ar)
            .arg("rcs")
            .arg(&lib_path)
            .arg(&obj_path)
            .output()
            .map_err(|e| format!("failed to invoke archiver `{ar}`: {e}"))?;
        if !ar_out.status.success() {
            return Err(format!(
                "archiver `{ar}` failed creating `{}` (status {}):\n{}",
                lib_path.display(),
                ar_out.status,
                String::from_utf8_lossy(&ar_out.stderr)
            ));
        }

        fs::write(&stamp_path, stamp_body)
            .map_err(|e| format!("failed to write `{}`: {e}", stamp_path.display()))?;
    }

    println!("cargo:rustc-link-search=native={}", out_dir.display());
    println!("cargo:rustc-link-lib=static=dana_sqlite3");
    println!("cargo:rustc-link-lib=m");
    Ok(())
}

fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a_2f98,
        0x7137_4491,
        0xb5c0_fbcf,
        0xe9b5_dba5,
        0x3956_c25b,
        0x59f1_11f1,
        0x923f_82a4,
        0xab1c_5ed5,
        0xd807_aa98,
        0x1283_5b01,
        0x2431_85be,
        0x550c_7dc3,
        0x72be_5d74,
        0x80de_b1fe,
        0x9bdc_06a7,
        0xc19b_f174,
        0xe49b_69c1,
        0xefbe_4786,
        0x0fc1_9dc6,
        0x240c_a1cc,
        0x2de9_2c6f,
        0x4a74_84aa,
        0x5cb0_a9dc,
        0x76f9_88da,
        0x983e_5152,
        0xa831_c66d,
        0xb003_27c8,
        0xbf59_7fc7,
        0xc6e0_0bf3,
        0xd5a7_9147,
        0x06ca_6351,
        0x1429_2967,
        0x27b7_0a85,
        0x2e1b_2138,
        0x4d2c_6dfc,
        0x5338_0d13,
        0x650a_7354,
        0x766a_0abb,
        0x81c2_c92e,
        0x9272_2c85,
        0xa2bf_e8a1,
        0xa81a_664b,
        0xc24b_8b70,
        0xc76c_51a3,
        0xd192_e819,
        0xd699_0624,
        0xf40e_3585,
        0x106a_a070,
        0x19a4_c116,
        0x1e37_6c08,
        0x2748_774c,
        0x34b0_bcb5,
        0x391c_0cb3,
        0x4ed8_aa4a,
        0x5b9c_ca4f,
        0x682e_6ff3,
        0x748f_82ee,
        0x78a5_636f,
        0x84c8_7814,
        0x8cc7_0208,
        0x90be_fffa,
        0xa450_6ceb,
        0xbef9_a3f7,
        0xc671_78f2,
    ];
    let mut state: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];

    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while padded.len() % 64 != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (i, word_bytes) in chunk.as_chunks::<4>().0.iter().enumerate() {
            w[i] = u32::from_be_bytes(*word_bytes);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
        state[4] = state[4].wrapping_add(e);
        state[5] = state[5].wrapping_add(f);
        state[6] = state[6].wrapping_add(g);
        state[7] = state[7].wrapping_add(h);
    }

    let mut out = String::with_capacity(64);
    for word in state {
        for byte in word.to_be_bytes() {
            let _ = write!(out, "{byte:02x}");
        }
    }
    out
}

fn find_homebrew_lib_dir(formula: &str) -> Option<PathBuf> {
    if let Some(prefix) = std::env::var_os("HOMEBREW_PREFIX") {
        let candidate = PathBuf::from(prefix).join("opt").join(formula).join("lib");
        if candidate.is_dir() {
            return Some(candidate);
        }
    }
    for prefix in ["/opt/homebrew", "/usr/local"] {
        let candidate = Path::new(prefix).join("opt").join(formula).join("lib");
        if candidate.is_dir() {
            return Some(candidate);
        }
    }
    None
}

fn link_system_lib(
    pkg_name: &str,
    fallback_libs: &[&str],
    homebrew_formula: Option<&str>,
    header_hint: &str,
    install_pkg: &str,
) {
    if let Ok(out) = Command::new("pkg-config")
        .args(["--libs", pkg_name])
        .output()
        && out.status.success()
    {
        let stdout = String::from_utf8_lossy(&out.stdout);
        let mut emitted = false;
        for token in stdout.split_whitespace() {
            if let Some(dir) = token.strip_prefix("-L") {
                println!("cargo:rustc-link-search=native={dir}");
            } else if let Some(lib) = token.strip_prefix("-l") {
                println!("cargo:rustc-link-lib={lib}");
                emitted = true;
            }
        }
        if emitted {
            return;
        }
    }

    let is_macos = std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("macos");
    let mut found_homebrew = false;
    if is_macos
        && let Some(formula) = homebrew_formula
        && let Some(lib_dir) = find_homebrew_lib_dir(formula)
    {
        println!("cargo:rustc-link-search=native={}", lib_dir.display());
        found_homebrew = true;
    }

    if !(is_macos && (homebrew_formula.is_none() || found_homebrew))
        && !Path::new(header_hint).exists()
    {
        println!(
            "cargo:warning=Could not locate `{pkg_name}` via pkg-config or `{header_hint}`; \
             install `{install_pkg}` if linking fails."
        );
    }
    for lib in fallback_libs {
        println!("cargo:rustc-link-lib={lib}");
    }
}
