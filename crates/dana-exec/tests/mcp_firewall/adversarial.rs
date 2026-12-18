#![forbid(unsafe_code)]

use crate::{extract_tool_text, send_rpc_batch, temp_dir, write_mode_0600};
use dana_core::frontend::json::{self, Json};
use dana_core::host::policy::Policy;
use dana_exec::db::sqlite::{SqliteConn, SqliteOpenMode};
use dana_exec::formats::fs_safe::host_file_identity;
use dana_exec::mcp::firewall::{FirewallContext, scrub_error, scrub_text};
use dana_exec::mcp::rpc::{MAX_RPC_LINE_BYTES, serve_stdio};
use dana_exec::mcp::{McpConfig, parse_mcp_args};
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, BufRead, Cursor, Read, Write};
use std::path::Path;
use std::process::{Command, Stdio};

#[test]
fn host_isolation_rejects_host_files_hardlinks_atomic_rename_and_oversized_files()
-> Result<(), String> {
    let dir = temp_dir("isolation")?;
    let ws = dir.join("ws");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;

    let ws_pol = ws.join("host.policy");
    fs::write(&ws_pol, "min_group_size 5\n").map_err(|e| e.to_string())?;
    assert!(
        parse_mcp_args(&[
            "--workspace".into(),
            ws.to_string_lossy().into(),
            "--policy".into(),
            ws_pol.to_string_lossy().into(),
        ])
        .is_err()
    );

    let ws_lock = ws.join("host.lock");
    fs::write(
        &ws_lock,
        "file \"a.csv\" {\n  row []\n  order []\n  x: bigint []\n}\n",
    )
    .map_err(|e| e.to_string())?;
    assert!(
        parse_mcp_args(&[
            "--workspace".into(),
            ws.to_string_lossy().into(),
            "--lock".into(),
            ws_lock.to_string_lossy().into(),
        ])
        .is_err()
    );

    for bad_flag in [
        "--allow-export=true",
        "--allow-preview=true",
        "--show-constants",
        "--show-constants=true",
        "--root=/tmp",
        "--db=Store=/tmp/a.sqlite",
        "--secret-file=k=/tmp/s.key",
    ] {
        let Err(err) = parse_mcp_args(&[
            "--workspace".into(),
            ws.to_string_lossy().into(),
            bad_flag.into(),
        ]) else {
            return Err(format!("flag must be rejected: {bad_flag}"));
        };
        assert!(
            err.contains("forbidden on 'dana mcp'"),
            "expected explicit forbidden error for {bad_flag}, got: {err}"
        );
    }

    let host_dir = dir.join("host_private");
    fs::create_dir_all(&host_dir).map_err(|e| e.to_string())?;
    let host_pol = host_dir.join("dana.policy");
    fs::write(&host_pol, "min_group_size 5\n").map_err(|e| e.to_string())?;

    let external_file = host_dir.join("untracked_external.txt");
    fs::write(&external_file, "schema Leaked { x: Int }\n").map_err(|e| e.to_string())?;

    #[cfg(unix)]
    {
        fs::hard_link(&host_pol, ws.join("aliased_pol.dana")).map_err(|e| e.to_string())?;
        fs::hard_link(&external_file, ws.join("hardlinked_ext.dana")).map_err(|e| e.to_string())?;
    }

    fs::write(ws.join(".dana"), "schema S { x: Int }\n").map_err(|e| e.to_string())?;
    fs::write(ws.join("huge.dana"), "a".repeat(MAX_RPC_LINE_BYTES + 16))
        .map_err(|e| e.to_string())?;

    let cfg = McpConfig::with_host_files(
        ws.clone(),
        Policy::default(),
        None,
        std::slice::from_ref(&host_pol),
        None,
    )?;

    let rotated_tmp = host_dir.join("dana.policy.new");
    fs::write(&rotated_tmp, "min_group_size 6\n").map_err(|e| e.to_string())?;
    fs::rename(&rotated_tmp, &host_pol).map_err(|e| e.to_string())?;
    if let Some(new_id) = host_file_identity(&host_pol) {
        assert!(
            cfg.is_forbidden_host_identity(new_id),
            "re-stat must catch post-startup atomic-rename inode rotation"
        );
    }
    #[cfg(unix)]
    fs::hard_link(&host_pol, ws.join("rotated_pol.dana")).map_err(|e| e.to_string())?;

    let resps = send_rpc_batch(
        &cfg,
        &[
            r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"check","arguments":{"file":"aliased_pol.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"check","arguments":{"file":"rotated_pol.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"check","arguments":{"file":"hardlinked_ext.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"check","arguments":{"file":".dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"check","arguments":{"file":"sub\\x.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"check","arguments":{"file":"huge.dana"}}}"#,
        ],
    )?;
    for resp in &resps {
        let (txt, is_err) = extract_tool_text(resp)?;
        assert!(is_err, "expected rejection: {txt}");
        assert!(!txt.contains("min_group_size"));
        assert!(!txt.contains("Leaked"));
    }
    #[cfg(unix)]
    {
        let (rot_txt, _) = extract_tool_text(&resps[1])?;
        assert!(
            rot_txt.contains("host-protected"),
            "expected re-stat host-protected denial on rotated inode, got: {rot_txt}"
        );
        let (hl_txt, _) = extract_tool_text(&resps[2])?;
        assert!(
            hl_txt.contains("hardlinks are forbidden"),
            "expected nlink > 1 denial on untracked hardlink, got: {hl_txt}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn relative_paths_uri_punctuation_trimmed_secrets_and_min_len_threshold() -> Result<(), String> {
    let dir = temp_dir("scrub")?;
    let ws = dir.join("ws");
    let host_dir = dir.join("host");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;
    fs::create_dir_all(&host_dir).map_err(|e| e.to_string())?;

    let mut fw = FirewallContext::default();
    fw.add_path(Path::new("."));
    fw.add_path(Path::new("/"));
    fw.add_path(Path::new("data"));
    fw.add_path(Path::new("ws"));
    fw.add_secret_value(b"test");
    fw.add_secret_value(b"none");
    fw.add_secret_value(b"rows");
    let prose = "Dana v2.0 reads data/rows.csv from ws in test mode with none and returns 4.00.";
    assert_eq!(scrub_text(prose, &fw, true), prose);

    let sec_file = host_dir.join("bearer.secret");
    write_mode_0600(&sec_file, b"TRIMMED_BEARER_TOKEN_987654\n")?;
    let pg_pw_file = host_dir.join("pg.pw");
    write_mode_0600(&pg_pw_file, b"PG_FILE_SECRET_55555\r\n")?;

    let mut dbs = BTreeMap::new();
    dbs.insert(
        "PgInline".into(),
        "postgres://admin:p,a)ss_word@db.internal:5432/prod".into(),
    );
    dbs.insert(
        "PgFile".into(),
        format!(
            "postgres://reader@db.internal:5432/prod?password_file={}",
            pg_pw_file.display()
        ),
    );
    let mut secs = BTreeMap::new();
    secs.insert("tok".into(), sec_file);

    let host_fw = FirewallContext::from_host_bindings(&ws, &ws, None, &[], None, &dbs, &secs);

    let raw = format!(
        "err1='postgres://admin:p,a)ss_word@db.internal:5432/prod', \
         json={{\"a\":\"postgres://u:secret99@h:5432\",\"b\":\"keep@example.org\"}} \
         upper=POSTGRES://u:UPPASS@h/d?password_file=/srv/pw&sslmode=verify-full \
         https=https://u:TOK77@api.example.org/v1?api_key=K999&page=1 \
         hdr=Authorization: Bearer ShortTok \
         plain=TRIMMED_BEARER_TOKEN_987654 \
         pgpw=PG_FILE_SECRET_55555 \
         path={}",
        pg_pw_file.display()
    );
    let clean = scrub_error(&raw, &host_fw);
    for forbidden in [
        "p,a)ss_word",
        "secret99",
        "UPPASS",
        "/srv/pw",
        "TOK77",
        "K999",
        "ShortTok",
        "TRIMMED_BEARER_TOKEN_987654",
        "PG_FILE_SECRET_55555",
    ] {
        assert!(
            !clean.contains(forbidden),
            "leaked '{forbidden}' in: {clean}"
        );
    }
    assert!(clean.contains("\"b\":\"keep@example.org\""));
    assert!(clean.contains("page=1"));
    assert!(clean.contains("sslmode=verify-full"));
    assert!(!clean.contains(&host_dir.to_string_lossy().into_owned()));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

struct InterruptedOnceReader {
    data: Cursor<Vec<u8>>,
    interrupted: bool,
}

impl Read for InterruptedOnceReader {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.data.read(buf)
    }
}

impl BufRead for InterruptedOnceReader {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        if !self.interrupted {
            self.interrupted = true;
            return Err(io::Error::new(io::ErrorKind::Interrupted, "eintr"));
        }
        self.data.fill_buf()
    }

    fn consume(&mut self, amt: usize) {
        self.data.consume(amt);
    }
}

#[test]
fn jsonrpc_protocol_hardening_notifications_params_ids_and_recovery() -> Result<(), String> {
    let dir = temp_dir("rpc_hardening")?;
    let ws = dir.join("ws");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;
    fs::write(ws.join("a.dana"), "schema S { x: Int }\n").map_err(|e| e.to_string())?;

    let cfg = McpConfig::new(ws.clone(), Policy::default(), None)?;

    let long_id = format!(
        r#"{{"jsonrpc":"2.0","id":"{}","method":"ping"}}"#,
        "z".repeat(2048)
    );
    let long_method = format!(
        r#"{{"jsonrpc":"2.0","id":10,"method":"{}"}}"#,
        "m".repeat(5000)
    );
    let bidi_id_req = "{\"jsonrpc\":\"2.0\",\"id\":\"req\u{202e}1\",\"method\":\"ping\"}";

    let resps = send_rpc_batch(
        &cfg,
        &[
            r#"{"jsonrpc":"2.0","method":"tools/call","params":{"name":"check","arguments":{"file":"a.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":1,"method":"notifications/initialized"}"#,
            r#"{"jsonrpc":"2.0","id":2,"method":"initialize","params":"bad"}"#,
            r#"{"jsonrpc":"2.0","id":3,"method":"ping","params":{"extra":1}}"#,
            r#"{"jsonrpc":"2.0","id":4,"method":"tools/list","params":{"extra":1}}"#,
            r#"{"jsonrpc":"2.0","id":{},"method":"ping"}"#,
            &long_id,
            r#"[]"#,
            r#"{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{"name":"guide","arguments":{"x":1}}}"#,
            &long_method,
        ],
    )?;

    assert_eq!(resps.len(), 9);
    for (idx, r) in resps.iter().enumerate() {
        assert!(
            r.obj_get("error").is_some(),
            "request {idx} must error: {r:?}"
        );
    }
    let Some(Json::String(long_err)) = resps[8].obj_get("error").and_then(|e| e.obj_get("message"))
    else {
        return Err("missing error message for long method".into());
    };
    assert!(long_err.len() < 256, "error message amplified: {long_err}");

    let mut wire_out = Vec::new();
    serve_stdio(
        &cfg,
        Cursor::new(format!("{bidi_id_req}\n").as_bytes()),
        &mut wire_out,
    )?;
    let wire_str = String::from_utf8(wire_out).map_err(|e| e.to_string())?;
    assert!(!wire_str.contains('\u{202e}'));
    assert!(wire_str.contains("\\u202e"));
    let parsed_bidi = json::parse(wire_str.trim())?;
    assert_eq!(
        parsed_bidi.obj_get("id"),
        Some(&Json::String("req\u{202e}1".into()))
    );

    let mut mixed_in = Vec::new();
    mixed_in.extend_from_slice(&[0xff, 0xfe, b'\n']);
    mixed_in.extend_from_slice(
        format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"ping\",\"pad\":\"{}\"}}\n",
            "x".repeat(MAX_RPC_LINE_BYTES + 32)
        )
        .as_bytes(),
    );
    mixed_in.extend_from_slice(br#"{"jsonrpc":"2.0","id":2,"method":"ping"}"#);
    mixed_in.push(b'\n');

    let mut mixed_out = Vec::new();
    let eintr_reader = InterruptedOnceReader {
        data: Cursor::new(mixed_in),
        interrupted: false,
    };
    serve_stdio(&cfg, eintr_reader, &mut mixed_out)?;
    let out_str = String::from_utf8(mixed_out).map_err(|e| e.to_string())?;
    let lines: Vec<Json> = out_str
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(json::parse)
        .collect::<Result<Vec<_>, _>>()?;
    assert_eq!(lines.len(), 3);
    assert!(lines[0].obj_get("error").is_some());
    assert!(lines[1].obj_get("error").is_some());
    assert!(lines[2].obj_get("result").is_some());

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn env_host_paths_hardlinks_blocked_and_dry_run_removed() -> Result<(), String> {
    let dir = temp_dir("env_mcp")?;
    let ws = dir.join("ws");
    let host = dir.join("host");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;
    fs::create_dir_all(&host).map_err(|e| e.to_string())?;

    let sq_a = host.join("a.sqlite");
    let conn = SqliteConn::open_nofollow(
        sq_a.to_str().ok_or("non-utf8")?,
        SqliteOpenMode::ReadWriteCreate,
    )
    .map_err(|e| e.to_string())?;
    conn.execute_batch("CREATE TABLE rec (id INTEGER PRIMARY KEY NOT NULL);")
        .map_err(|e| e.to_string())?;

    let prot_src = r#"
schema Rec {
  id: Int [pii]
  key(.id)
}
source r = db(Store, "rec") as Rec
sink out = stdout from r
"#;
    fs::write(ws.join("prot.dana"), prot_src).map_err(|e| e.to_string())?;

    let lock_txt = "\
database Store sqlite\n\
table \"rec\" {\n  row []\n  order []\n  id: bigint [pii]\n  key(.id)\n}\n";
    let pol_txt = "allow read db Store \"rec\" [pii]\n";

    let env_pol = host.join("env.policy");
    let env_lock = host.join("env.lock");
    fs::write(&env_pol, pol_txt).map_err(|e| e.to_string())?;
    fs::write(&env_lock, lock_txt).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    {
        fs::hard_link(&env_pol, ws.join("env_pol_alias.dana")).map_err(|e| e.to_string())?;
        fs::hard_link(&sq_a, ws.join("env_db_alias.dana")).map_err(|e| e.to_string())?;
    }

    let bin = env!("CARGO_BIN_EXE_dana");
    for (env_k, env_v, want_prefix) in [
        (
            "DANA_DB_Store",
            sq_a.to_string_lossy().into_owned(),
            "DANA_DB_*",
        ),
        (
            "DANA_SECRET_k",
            "ENV_SECRET_SHOULD_NEVER_LEAK".to_owned(),
            "DANA_SECRET_*",
        ),
        (
            "DANA_ROOT",
            host.to_string_lossy().into_owned(),
            "DANA_ROOT",
        ),
    ] {
        let mut bad = Command::new(bin);
        bad.env_remove("DANA_ROOT")
            .env_remove("DANA_POLICY")
            .env_remove("DANA_LOCK");
        for (k, _) in std::env::vars() {
            if k.starts_with("DANA_DB_") || k.starts_with("DANA_SECRET_") {
                bad.env_remove(&k);
            }
        }
        let res = bad
            .args(["mcp", "--workspace", &ws.to_string_lossy()])
            .env("DANA_POLICY", &env_pol)
            .env("DANA_LOCK", &env_lock)
            .env(env_k, &env_v)
            .output()
            .map_err(|e| e.to_string())?;
        assert!(
            !res.status.success(),
            "{env_k} must fail closed on dana mcp"
        );
        let err = String::from_utf8_lossy(&res.stderr);
        assert!(err.contains(want_prefix), "{err}");
        assert!(!err.contains(&env_v), "env value leaked: {err}");
    }

    let mut cmd = Command::new(bin);
    cmd.env_remove("DANA_ROOT")
        .env_remove("DANA_POLICY")
        .env_remove("DANA_LOCK");
    for (k, _) in std::env::vars() {
        if k.starts_with("DANA_DB_") || k.starts_with("DANA_SECRET_") {
            cmd.env_remove(&k);
        }
    }
    let mut child = cmd
        .args(["mcp", "--workspace", &ws.to_string_lossy()])
        .env("DANA_POLICY", &env_pol)
        .env("DANA_LOCK", &env_lock)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    {
        let stdin = child.stdin.as_mut().ok_or("missing stdin")?;
        writeln!(
            stdin,
            r#"{{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{{"name":"check","arguments":{{"file":"env_pol_alias.dana"}}}}}}"#
        )
        .map_err(|e| e.to_string())?;
        writeln!(
            stdin,
            r#"{{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{{"name":"dry_run","arguments":{{"file":"prot.dana"}}}}}}"#
        )
        .map_err(|e| e.to_string())?;
        writeln!(
            stdin,
            r#"{{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{{"name":"check","arguments":{{"file":"prot.dana"}}}}}}"#
        )
        .map_err(|e| e.to_string())?;
    }
    let output = child.wait_with_output().map_err(|e| e.to_string())?;
    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).map_err(|e| e.to_string())?;
    let resps: Vec<Json> = stdout
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(json::parse)
        .collect::<Result<Vec<_>, _>>()?;
    assert_eq!(resps.len(), 3);
    let (r0, e0) = extract_tool_text(&resps[0])?;
    assert!(e0, "env policy hardlink must be rejected: {r0}");
    assert!(
        resps[1].obj_get("error").is_some(),
        "dry_run must be rejected"
    );
    let (r2, e2) = extract_tool_text(&resps[2])?;
    assert!(!e2, "check should succeed: {r2}");
    assert!(r2.starts_with("ok (digest: "));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn mcp_explain_masks_validate_pattern_and_rejects_show_constants_argument() -> Result<(), String> {
    let dir = temp_dir("mcp-mask-pat")?;
    let ws = dir.join("ws");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;
    let src = r#"schema Row {
  code: Text
}
source rows = file("rows.csv") as Row
pipeline clean = rows.ok |> derive(ok_code: validate_pattern(.code, "^[A-Z]{2}-[0-9]{4}$")) |> limit(5)
sink out = stdout from clean
"#;
    fs::write(ws.join("job.dana"), src).map_err(|e| e.to_string())?;
    fs::write(
        ws.join("bad_imp.dana"),
        "import \"missing.dana\" test \"t\" { fake_secret(\"k\", \"CANARY_MCP_IMP_999\") assert 1 == 1 }\n",
    )
    .map_err(|e| e.to_string())?;
    fs::write(
        ws.join("bad_chk.dana"),
        "schema Row { code: Text }\nsource rows = file(\"rows.csv\") as Row\nsink out = stdout from rows.ok\ntest \"t\" { fake_secret(\"k\", \"CANARY_MCP_CHK_999\") assert false == 1 }\n",
    )
    .map_err(|e| e.to_string())?;
    let policy = dana_core::host::policy::parse_policy(br#"allow read file "rows.csv" []"#)
        .map_err(|e| e.to_string())?;
    let lock = dana_core::host::lock::parse_lock(
        br#"file "rows.csv" {
  row []
  order []
  code: text []
}
"#,
    )
    .map_err(|e| e.to_string())?;
    let cfg = McpConfig::new(ws, policy, Some(lock))?;

    let resps = send_rpc_batch(
        &cfg,
        &[
            r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"explain","arguments":{"file":"job.dana"},"_meta":{"progressToken":"tok-1"}}}"#,
            r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"explain","arguments":{"file":"job.dana","show_constants":true}}}"#,
            r#"{"jsonrpc":"2.0","id":3,"method":"tools/list","params":{"_meta":{"trace":"1"}}}"#,
            r#"{"jsonrpc":"2.0","id":4,"method":"ping","params":{"_meta":{}}}"#,
            r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"explain","arguments":{"file":"job.dana"},"_meta":"bad"}}"#,
            r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"explain","arguments":{"file":"job.dana"},"_meta":null}}"#,
            r#"{"jsonrpc":"2.0","id":7,"method":"initialize","params":{"_meta":123}}"#,
            r#"{"jsonrpc":"2.0","id":8,"method":"ping","params":{"_meta":null}}"#,
            r#"{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{"name":"explain","arguments":{"file":"bad_imp.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":10,"method":"tools/call","params":{"name":"explain","arguments":{"file":"bad_chk.dana"}}}"#,
        ],
    )?;
    assert_eq!(resps.len(), 10);
    let (txt, is_err) = extract_tool_text(&resps[0])?;
    assert!(!is_err, "explain failed: {txt}");
    assert!(txt.contains("validate_pattern(.code, <Text>)"), "{txt}");
    assert!(txt.contains(r#""constants":"masked""#), "{txt}");
    assert!(!txt.contains("^[A-Z]{2}-[0-9]{4}$"), "{txt}");
    assert!(!txt.contains("n=5"), "{txt}");

    let err = resps[1].obj_get("error").ok_or("expected JSON-RPC error")?;
    assert_eq!(err.obj_get("code"), Some(&Json::Number("-32602".into())));
    let list_res = resps[2]
        .obj_get("result")
        .ok_or("tools/list with _meta must succeed")?;
    let Some(Json::Array(tools)) = list_res.obj_get("tools") else {
        return Err("missing tools array".into());
    };
    assert_eq!(tools.len(), 6);
    for tool in tools {
        let ann = tool
            .obj_get("annotations")
            .ok_or("missing tool annotations")?;
        assert_eq!(ann.obj_get("readOnlyHint"), Some(&Json::Bool(true)));
        assert_eq!(ann.obj_get("destructiveHint"), Some(&Json::Bool(false)));
        assert_eq!(ann.obj_get("openWorldHint"), Some(&Json::Bool(false)));
    }
    assert!(
        resps[3].obj_get("result").is_some(),
        "ping with _meta must succeed"
    );
    for idx in [4usize, 5, 6, 7] {
        let bad_meta = resps[idx]
            .obj_get("error")
            .ok_or("expected non-object _meta error")?;
        assert_eq!(
            bad_meta.obj_get("code"),
            Some(&Json::Number("-32602".into()))
        );
    }
    let (imp_txt, imp_err) = extract_tool_text(&resps[8])?;
    assert!(imp_err, "missing import explain must fail: {imp_txt}");
    assert!(!imp_txt.contains("CANARY_MCP_IMP_999"), "{imp_txt}");
    let (chk_txt, chk_err) = extract_tool_text(&resps[9])?;
    assert!(chk_err, "broken fixture explain must fail: {chk_txt}");
    assert!(!chk_txt.contains("CANARY_MCP_CHK_999"), "{chk_txt}");

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
