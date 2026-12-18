#![no_main]

use dana_core::host::policy::Policy;
use dana_exec::mcp::McpConfig;
use dana_exec::mcp::rpc::serve_stdio;
use libfuzzer_sys::fuzz_target;
use std::io::Cursor;
use std::sync::OnceLock;

fn fuzz_mcp_cfg() -> &'static McpConfig {
    static CFG: OnceLock<McpConfig> = OnceLock::new();
    CFG.get_or_init(|| {
        let dir = std::env::temp_dir().join(format!("dana_fuzz_mcp_{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        match McpConfig::new(dir, Policy::default(), None) {
            Ok(cfg) => cfg,
            Err(e) => panic!("failed to initialize fuzz McpConfig: {e}"),
        }
    })
}

fuzz_target!(|data: &[u8]| {
    if data.len() > 64 * 1024 {
        return;
    }
    let cfg = fuzz_mcp_cfg();
    let mut out = Vec::new();
    let _ = serve_stdio(cfg, Cursor::new(data), &mut out);
});
