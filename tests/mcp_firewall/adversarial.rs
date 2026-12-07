#![forbid(unsafe_code)]

use crate::{extract_tool_text, send_rpc_batch, temp_dir, write_mode_0600};
use dana::ffi::{SqliteConn, SqliteOpenMode, StepResult};
use dana::frontend::json::{self, Json};
use dana::host::lock::parse_lock;
use dana::host::policy::{Policy, parse_policy};
use dana::mcp::firewall::{FirewallContext, scrub_error, scrub_text, untrusted_handle};
use dana::mcp::rpc::{MAX_RPC_LINE_BYTES, serve_stdio};
use dana::mcp::{McpConfig, parse_mcp_args};
use dana::net::https::HttpsRuntimeOptions;
use dana::runtime::dry_run::PROTECTED_DRY_RUN_ACK;
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, BufRead, Cursor, Read, Write};
use std::path::Path;
use std::process::{Command, Stdio};

#[test]
fn host_isolation_rejects_overlap_host_files_hardlinks_and_oversized_files() -> Result<(), String> {
    let dir = temp_dir("isolation")?;
    let ws = dir.join("ws");
    let nested_root = ws.join("data");
    let outer_root = dir.join("root");
    let ws_in_root = outer_root.join("ws_child");
    fs::create_dir_all(&nested_root).map_err(|e| e.to_string())?;
    fs::create_dir_all(&ws_in_root).map_err(|e| e.to_string())?;

    assert!(
        McpConfig::new(
            ws.clone(),
            Policy::default(),
            None,
            Some(ws.clone()),
            BTreeMap::new(),
            BTreeMap::new(),
            HttpsRuntimeOptions::default(),
        )
        .is_err()
    );
    assert!(
        McpConfig::new(
            ws.clone(),
            Policy::default(),
            None,
            Some(nested_root),
            BTreeMap::new(),
            BTreeMap::new(),
            HttpsRuntimeOptions::default(),
        )
        .is_err()
    );
    assert!(
        McpConfig::new(
            ws_in_root,
            Policy::default(),
            None,
            Some(outer_root),
            BTreeMap::new(),
            BTreeMap::new(),
            HttpsRuntimeOptions::default(),
        )
        .is_err()
    );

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

    let ws_sec = ws.join("sec.key");
    write_mode_0600(&ws_sec, b"SUPER_SECRET_INSIDE_WORKSPACE_1234567890")?;
    let mut bad_sec = BTreeMap::new();
    bad_sec.insert("k".into(), ws_sec);
    assert!(
        McpConfig::new(
            ws.clone(),
            Policy::default(),
            None,
            None,
            BTreeMap::new(),
            bad_sec,
            HttpsRuntimeOptions::default(),
        )
        .is_err()
    );

    let ws_db = ws.join("prod.sqlite");
    fs::write(&ws_db, b"").map_err(|e| e.to_string())?;
    let mut bad_db = BTreeMap::new();
    bad_db.insert("Store".into(), ws_db.to_string_lossy().into());
    assert!(
        McpConfig::new(
            ws.clone(),
            Policy::default(),
            None,
            None,
            bad_db,
            BTreeMap::new(),
            HttpsRuntimeOptions::default(),
        )
        .is_err()
    );

    let mut bad_pg_pw = BTreeMap::new();
    bad_pg_pw.insert(
        "Pg".into(),
        format!(
            "postgres://u@db.example:5432/prod?password_file={}",
            ws.join("pg.pw").display()
        ),
    );
    assert!(
        McpConfig::new(
            ws.clone(),
            Policy::default(),
            None,
            None,
            bad_pg_pw,
            BTreeMap::new(),
            HttpsRuntimeOptions::default(),
        )
        .is_err()
    );

    assert!(
        parse_mcp_args(&[
            "--workspace".into(),
            ws.to_string_lossy().into(),
            "--allow-export=true".into(),
        ])
        .is_err()
    );

    let host_dir = dir.join("host_private");
    fs::create_dir_all(&host_dir).map_err(|e| e.to_string())?;
    let host_sec = host_dir.join("key.bin");
    write_mode_0600(
        &host_sec,
        b"HOST_SECRET_KEY_VALUE_ABCDEFGHIJKLMNOPQRSTUVWXYZ",
    )?;
    let hardlinked = ws.join("aliased.dana");
    fs::hard_link(&host_sec, &hardlinked).map_err(|e| e.to_string())?;

    fs::write(ws.join(".dana"), "schema S { x: Int }\n").map_err(|e| e.to_string())?;
    fs::write(ws.join("huge.dana"), "a".repeat(MAX_RPC_LINE_BYTES + 16))
        .map_err(|e| e.to_string())?;

    let mut sec_map = BTreeMap::new();
    sec_map.insert("k".into(), host_sec);
    let cfg = McpConfig::new(
        ws.clone(),
        Policy::default(),
        None,
        None,
        BTreeMap::new(),
        sec_map,
        HttpsRuntimeOptions::default(),
    )?;

    let resps = send_rpc_batch(
        &cfg,
        &[
            r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"check","arguments":{"file":"aliased.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"check","arguments":{"file":".dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"check","arguments":{"file":"sub\\x.dana"}}}"#,
            r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"check","arguments":{"file":"huge.dana"}}}"#,
        ],
    )?;
    for resp in &resps {
        let (txt, is_err) = extract_tool_text(resp)?;
        assert!(is_err, "expected rejection: {txt}");
        assert!(!txt.contains("HOST_SECRET_KEY_VALUE"));
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn relative_paths_uri_punctuation_trimmed_secrets_and_debug_scrubbing() -> Result<(), String> {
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
    let prose = "Dana v2.0 reads data/rows.csv from ws and returns 4.00.";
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

    let cfg = McpConfig::new(
        ws.clone(),
        Policy::default(),
        None,
        None,
        dbs,
        secs,
        HttpsRuntimeOptions::default(),
    )?;

    let dbg = format!("{cfg:?}");
    assert!(!dbg.contains("p,a)ss_word"));
    assert!(!dbg.contains("TRIMMED_BEARER_TOKEN_987654"));
    assert!(!dbg.contains("PG_FILE_SECRET_55555"));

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
    let clean = scrub_error(&raw, &cfg.firewall);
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

    let cfg = McpConfig::new(
        ws.clone(),
        Policy::default(),
        None,
        None,
        BTreeMap::new(),
        BTreeMap::new(),
        HttpsRuntimeOptions::default(),
    )?;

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
            r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"fake","arguments":{"file":"a.dana","rows":0}}}"#,
            r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"fake","arguments":{"file":"a.dana","rows":1001}}}"#,
            r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"fake","arguments":{"file":"a.dana","rows":1.5}}}"#,
            r#"{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"fake","arguments":{"file":"a.dana","seed":-1}}}"#,
            r#"{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{"name":"guide","arguments":{"x":1}}}"#,
            &long_method,
        ],
    )?;

    assert_eq!(resps.len(), 13);
    for (idx, r) in resps.iter().enumerate() {
        assert!(
            r.obj_get("error").is_some(),
            "request {idx} must error: {r:?}"
        );
    }
    let Some(Json::String(long_err)) = resps[12]
        .obj_get("error")
        .and_then(|e| e.obj_get("message"))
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
fn dry_run_sqlite_indistinguishability_zero_writes_and_env_scrubbing() -> Result<(), String> {
    let dir = temp_dir("sqlite_mcp")?;
    let ws = dir.join("ws");
    let host = dir.join("host");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;
    fs::create_dir_all(&host).map_err(|e| e.to_string())?;

    let sq_a = host.join("a.sqlite");
    let sq_b = host.join("b.sqlite");
    for (path, val) in [(&sq_a, 42i64), (&sq_b, 99i64)] {
        let conn = SqliteConn::open_nofollow(
            path.to_str().ok_or("non-utf8")?,
            SqliteOpenMode::ReadWriteCreate,
        )
        .map_err(|e| e.to_string())?;
        conn.execute_batch(
            "CREATE TABLE rec (id INTEGER PRIMARY KEY NOT NULL, secret_num INTEGER NOT NULL);\
             CREATE TABLE pub_src (id INTEGER PRIMARY KEY NOT NULL, note TEXT NOT NULL);\
             CREATE TABLE pub_dst (id INTEGER PRIMARY KEY NOT NULL, note TEXT NOT NULL);",
        )
        .map_err(|e| e.to_string())?;
        let mut st = conn
            .prepare("INSERT INTO rec VALUES (?, ?)")
            .map_err(|e| e.to_string())?;
        st.bind_int64(1, 1).map_err(|e| e.to_string())?;
        st.bind_int64(2, val).map_err(|e| e.to_string())?;
        assert_eq!(st.step().map_err(|e| e.to_string())?, StepResult::Done);

        let mut st2 = conn
            .prepare("INSERT INTO pub_src VALUES (?, ?)")
            .map_err(|e| e.to_string())?;
        st2.bind_int64(1, 1).map_err(|e| e.to_string())?;
        st2.bind_text(2, "PROMPT_INJECTION_PAYLOAD")
            .map_err(|e| e.to_string())?;
        assert_eq!(st2.step().map_err(|e| e.to_string())?, StepResult::Done);
    }

    let prot_src = r#"
schema Rec {
  id: Int
  secret_num: Int [pii]
  key(.id)
}
source r = db(Store, "rec") as Rec
pipeline div_oracle = r |> derive(q: 100 / (.secret_num - 42)) |> select(.id, .q)
sink out = stdout from div_oracle
"#;
    let pub_src = r#"
schema Note {
  id: Int
  note: Text [untrusted]
  key(.id)
}
source n = db(Store, "pub_src") as Note
sink up = db_upsert(Store, "pub_dst", key: .id, allows: []) from n
"#;
    fs::write(ws.join("prot.dana"), prot_src).map_err(|e| e.to_string())?;
    fs::write(ws.join("pub.dana"), pub_src).map_err(|e| e.to_string())?;

    let lock_txt = "\
database Store sqlite\n\
table \"pub_dst\" {\n  row []\n  order []\n  id: bigint []\n  note: text [untrusted]\n  key(.id)\n}\n\
table \"pub_src\" {\n  row []\n  order []\n  id: bigint []\n  note: text [untrusted]\n  key(.id)\n}\n\
table \"rec\" {\n  row []\n  order []\n  id: bigint []\n  secret_num: bigint [pii]\n  key(.id)\n}\n";
    let pol_txt = "\
allow read db Store \"rec\" [pii]\n\
allow read db Store \"pub_src\" []\n\
allow read db Store \"pub_dst\" []\n\
allow write db Store \"pub_dst\" []\n";

    let policy = parse_policy(pol_txt.as_bytes()).map_err(|e| e.to_string())?;
    let lock = parse_lock(lock_txt.as_bytes()).map_err(|e| e.to_string())?;

    let mut dbs_a = BTreeMap::new();
    dbs_a.insert("Store".into(), sq_a.to_string_lossy().into());
    let mut dbs_b = BTreeMap::new();
    dbs_b.insert("Store".into(), sq_b.to_string_lossy().into());

    let cfg_a = McpConfig::new(
        ws.clone(),
        policy.clone(),
        Some(lock.clone()),
        None,
        dbs_a,
        BTreeMap::new(),
        HttpsRuntimeOptions::default(),
    )?;
    let cfg_b = McpConfig::new(
        ws.clone(),
        policy,
        Some(lock),
        None,
        dbs_b,
        BTreeMap::new(),
        HttpsRuntimeOptions::default(),
    )?;

    let req_prot = r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"dry_run","arguments":{"file":"prot.dana"}}}"#;
    let resp_a = send_rpc_batch(&cfg_a, &[req_prot])?;
    let resp_b = send_rpc_batch(&cfg_b, &[req_prot])?;
    assert_eq!(resp_a, resp_b);
    let (txt_a, err_a) = extract_tool_text(&resp_a[0])?;
    assert!(!err_a);
    assert_eq!(txt_a, PROTECTED_DRY_RUN_ACK);

    let req_pub = r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"dry_run","arguments":{"file":"pub.dana"}}}"#;
    let resp_pub = send_rpc_batch(&cfg_a, &[req_pub])?;
    let (pub_txt, pub_err) = extract_tool_text(&resp_pub[0])?;
    assert!(!pub_err, "unexpected error: {pub_txt}");
    assert!(pub_txt.contains("diff: inserts=1 updates=0 unchanged=0"));
    assert!(!pub_txt.contains("PROMPT_INJECTION_PAYLOAD"));
    assert!(pub_txt.contains(&untrusted_handle(b"PROMPT_INJECTION_PAYLOAD")));

    let verify_conn =
        SqliteConn::open_nofollow(sq_a.to_str().ok_or("non-utf8")?, SqliteOpenMode::ReadOnly)
            .map_err(|e| e.to_string())?;
    let mut cnt_st = verify_conn
        .prepare("SELECT COUNT(*) FROM pub_dst")
        .map_err(|e| e.to_string())?;
    assert_eq!(cnt_st.step().map_err(|e| e.to_string())?, StepResult::Row);
    assert_eq!(cnt_st.column_int64(0), 0);

    let env_pol = host.join("env.policy");
    let env_lock = host.join("env.lock");
    fs::write(&env_pol, pol_txt).map_err(|e| e.to_string())?;
    fs::write(&env_lock, lock_txt).map_err(|e| e.to_string())?;
    fs::hard_link(&env_pol, ws.join("env_pol_alias.dana")).map_err(|e| e.to_string())?;
    fs::hard_link(&sq_a, ws.join("env_db_alias.dana")).map_err(|e| e.to_string())?;

    let bin = env!("CARGO_BIN_EXE_dana");
    let mut child = Command::new(bin)
        .args(["mcp", "--workspace", &ws.to_string_lossy()])
        .env("DANA_POLICY", &env_pol)
        .env("DANA_LOCK", &env_lock)
        .env("DANA_DB_Store", &sq_a)
        .env("DANA_SECRET_k", "ENV_SECRET_SHOULD_NEVER_LEAK")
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
            r#"{{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{{"name":"check","arguments":{{"file":"env_db_alias.dana"}}}}}}"#
        )
        .map_err(|e| e.to_string())?;
        writeln!(
            stdin,
            r#"{{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{{"name":"dry_run","arguments":{{"file":"prot.dana"}}}}}}"#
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
    let (r1, e1) = extract_tool_text(&resps[1])?;
    assert!(e1, "env db hardlink must be rejected: {r1}");
    let (r2, e2) = extract_tool_text(&resps[2])?;
    assert!(!e2, "env-bound protected dry_run should succeed: {r2}");
    assert_eq!(r2, PROTECTED_DRY_RUN_ACK);

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
