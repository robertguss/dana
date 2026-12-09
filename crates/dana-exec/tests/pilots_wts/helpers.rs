#![forbid(unsafe_code)]

use dana_core::frontend::json::{self, Json};
use dana_exec::mcp::McpConfig;
use dana_exec::mcp::rpc::serve_stdio;
use std::env;
use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

static PILOT_SEQ: AtomicUsize = AtomicUsize::new(1);

pub struct TempDir {
    path: PathBuf,
}

impl TempDir {
    pub fn new(tag: &str) -> Result<Self, String> {
        let seq = PILOT_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = env::temp_dir().join(format!("dana-pilot-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).map_err(|e| e.to_string())?;
        Ok(Self { path })
    }

    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

pub fn set_dir_0700(path: &Path) -> Result<(), String> {
    fs::create_dir_all(path).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    fs::set_permissions(path, fs::Permissions::from_mode(0o700)).map_err(|e| e.to_string())?;
    Ok(())
}

pub fn assert_mode(path: &Path, expected: u32) -> Result<(), String> {
    #[cfg(unix)]
    {
        let mode = fs::metadata(path)
            .map_err(|e| e.to_string())?
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(
            mode,
            expected,
            "expected {:04o} on {}, got {:04o}",
            expected,
            path.display(),
            mode
        );
    }
    let _ = (path, expected);
    Ok(())
}

pub fn mcp_call(cfg: &McpConfig, tool: &str, file: &str) -> Result<(String, bool), String> {
    let req = format!(
        r#"{{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{{"name":"{tool}","arguments":{{"file":"{file}"}}}}}}"#
    );
    let mut out = Vec::new();
    serve_stdio(cfg, Cursor::new(format!("{req}\n").as_bytes()), &mut out)?;
    let parsed = json::parse(std::str::from_utf8(&out).map_err(|e| e.to_string())?.trim())?;
    let res = parsed
        .obj_get("result")
        .ok_or_else(|| format!("missing result in {parsed:?}"))?;
    let is_err = matches!(res.obj_get("isError"), Some(Json::Bool(true)));
    let Some(Json::Array(content)) = res.obj_get("content") else {
        return Err("missing content".into());
    };
    let Some(Json::String(txt)) = content.first().and_then(|c| c.obj_get("text")) else {
        return Err("missing text".into());
    };
    Ok((txt.clone(), is_err))
}

pub fn assert_no_sentinels(channel: &str, output: &str, sentinels: &[&str]) {
    for &s in sentinels {
        assert!(
            !output.contains(s),
            "PRIVACY LEAK on {channel}: found sentinel '{s}' in output: {output}"
        );
    }
}

pub fn assert_no_host_paths(channel: &str, output: &str, paths: &[&Path]) {
    for &p in paths {
        let raw = p.to_string_lossy();
        assert!(
            !output.contains(raw.as_ref()),
            "HOST PATH LEAK on {channel}: found '{raw}' in output: {output}"
        );
        if let Ok(canon) = fs::canonicalize(p) {
            let cs = canon.to_string_lossy();
            assert!(
                !output.contains(cs.as_ref()),
                "HOST PATH LEAK on {channel}: found canonical '{cs}' in output: {output}"
            );
        }
    }
}
