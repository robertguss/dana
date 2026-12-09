#![forbid(unsafe_code)]

use super::{dana_bin, temp_dir};
use dana_core::frontend::json::{self, Json};
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_exec::mcp::McpConfig;
use dana_exec::mcp::rpc::serve_stdio;
use std::collections::BTreeMap;
use std::fs;
use std::io::{Cursor, Write};
use std::process::{Command, Stdio};

fn write_file(path: &std::path::Path, content: &str) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    fs::write(path, content).map_err(|e| e.to_string())
}

fn extract_tool_text(resp: &Json) -> Result<(&str, bool), String> {
    let result = resp
        .obj_get("result")
        .ok_or_else(|| format!("missing result in {resp:?}"))?;
    let is_err = matches!(result.obj_get("isError"), Some(Json::Bool(true)));
    let Some(Json::Array(content)) = result.obj_get("content") else {
        return Err("missing content array".into());
    };
    let Some(first) = content.first() else {
        return Err("empty content array".into());
    };
    let Some(Json::String(txt)) = first.obj_get("text") else {
        return Err("missing text".into());
    };
    Ok((txt.as_str(), is_err))
}

#[test]
fn diamond_imports_hardlink_dedup_and_cli_execution() -> Result<(), String> {
    let dir = temp_dir("diamond")?;
    let ws = dir.join("ws");
    let root = dir.join("root");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;
    fs::create_dir_all(&root).map_err(|e| e.to_string())?;

    write_file(
        &ws.join("shared/common.dana"),
        r#"
tag campus
param floor_amt: Decimal = 5.00
schema Row {
  id: Int
  amt: Decimal [campus]
  key(.id)
}
fn bump(x: Decimal) -> Decimal { x + 1.00 }
"#,
    )?;
    write_file(
        &ws.join("shared/left.dana"),
        r#"
import "shared/common.dana"
fn bump_left(x: Decimal) -> Decimal { bump(x) + floor_amt }
"#,
    )?;
    write_file(
        &ws.join("shared/right.dana"),
        r#"
import "shared/common.dana"
pipeline filter_big(t: Table(Row)) = t |> where(.amt >= floor_amt)
"#,
    )?;
    #[cfg(unix)]
    fs::hard_link(ws.join("shared/common.dana"), ws.join("shared/alias.dana"))
        .map_err(|e| e.to_string())?;
    let alias_import = if cfg!(unix) {
        "import \"shared/alias.dana\"\n"
    } else {
        ""
    };
    write_file(
        &ws.join("main.dana"),
        &format!(
            r#"import "shared/left.dana"
import "shared/right.dana"
{alias_import}source rows = file("rows.csv") as Row
pipeline out_rows = filter_big(rows.ok) |> derive(adj: bump_left(.amt))
sink result = file("out.csv", private: true, allows: [campus]) from out_rows
test "diamond" {{
  fake_file(rows, table {{
    | id | amt |
    | --- | --- |
    | 1 | 2.00 |
    | 2 | 10.00 |
  }})
  assert table(out_rows) == table {{
    | id | amt | adj |
    | --- | --- | --- |
    | 2 | 10.00 | 16.00 |
  }}
}}
"#
        ),
    )?;

    let pol_path = dir.join("dana.policy");
    let lock_path = dir.join("schema.lock");
    write_file(
        &pol_path,
        "allow read file \"rows.csv\" [campus]\nallow write file \"out.csv\" [campus]\nallow export file \"out.csv\" [campus]\n",
    )?;
    write_file(
        &lock_path,
        "file \"rows.csv\" {\n  row []\n  order []\n  id: bigint []\n  amt: numeric [campus]\n  key(.id)\n}\n",
    )?;

    let bin = dana_bin();
    let chk = Command::new(&bin)
        .args([
            "check",
            ws.join("main.dana").to_str().ok_or("utf8")?,
            "--policy",
            pol_path.to_str().ok_or("utf8")?,
            "--lock",
            lock_path.to_str().ok_or("utf8")?,
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        chk.status.success(),
        "{}",
        String::from_utf8_lossy(&chk.stderr)
    );

    let tst = Command::new(&bin)
        .args([
            "test",
            ws.join("main.dana").to_str().ok_or("utf8")?,
            "--policy",
            pol_path.to_str().ok_or("utf8")?,
            "--lock",
            lock_path.to_str().ok_or("utf8")?,
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        tst.status.success(),
        "{}",
        String::from_utf8_lossy(&tst.stderr)
    );
    assert!(String::from_utf8_lossy(&tst.stdout).contains("ok (1 passed)"));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn import_security_cycles_traversal_symlinks_and_auditability_rejections() -> Result<(), String> {
    let dir = temp_dir("import_sec")?;
    let ws = dir.join("ws");
    let outside = dir.join("outside.dana");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;
    write_file(&outside, "fn secret_fn() -> Int { 1 }\n")?;

    let bin = dana_bin();
    let run_check = |file: &std::path::Path| -> Result<(bool, String), String> {
        let out = Command::new(&bin)
            .args(["check", file.to_str().ok_or("utf8")?])
            .output()
            .map_err(|e| e.to_string())?;
        Ok((
            out.status.success(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        ))
    };

    write_file(&ws.join("self_cycle.dana"), "import \"self_cycle.dana\"\n")?;
    let (ok, err) = run_check(&ws.join("self_cycle.dana"))?;
    assert!(!ok);
    assert!(err.contains("import cycle"), "{err}");
    assert!(err.contains("self_cycle.dana:1:"), "{err}");
    assert!(err.contains("^^^"), "{err}");

    write_file(
        &ws.join("cyc_a.dana"),
        "import \"cyc_b.dana\"\nfn a() -> Int { 1 }\n",
    )?;
    write_file(
        &ws.join("cyc_b.dana"),
        "import \"cyc_c.dana\"\nfn b() -> Int { 2 }\n",
    )?;
    write_file(
        &ws.join("cyc_c.dana"),
        "import \"cyc_a.dana\"\nfn c() -> Int { 3 }\n",
    )?;
    let (ok, err) = run_check(&ws.join("cyc_a.dana"))?;
    assert!(!ok);
    assert!(err.contains("import cycle"), "{err}");
    assert!(err.contains("cyc_c.dana:1:"), "{err}");

    #[cfg(unix)]
    {
        write_file(
            &ws.join("hl_entry.dana"),
            "import \"hl_alias.dana\"\nfn h() -> Int { 1 }\n",
        )?;
        fs::hard_link(ws.join("hl_entry.dana"), ws.join("hl_alias.dana"))
            .map_err(|e| e.to_string())?;
        let (ok, err) = run_check(&ws.join("hl_entry.dana"))?;
        assert!(!ok);
        assert!(err.contains("import cycle"), "{err}");

        use std::os::unix::fs::symlink;
        symlink(&outside, ws.join("sym_out.dana")).map_err(|e| e.to_string())?;
        write_file(&ws.join("use_sym_out.dana"), "import \"sym_out.dana\"\n")?;
        let (ok, err) = run_check(&ws.join("use_sym_out.dana"))?;
        assert!(!ok);
        assert!(err.contains("E0101"), "{err}");

        write_file(&ws.join("legit.dana"), "fn ok_fn() -> Int { 1 }\n")?;
        symlink(ws.join("legit.dana"), ws.join("sym_in.dana")).map_err(|e| e.to_string())?;
        write_file(&ws.join("use_sym_in.dana"), "import \"sym_in.dana\"\n")?;
        let (ok, err) = run_check(&ws.join("use_sym_in.dana"))?;
        assert!(!ok);
        assert!(err.contains("E0101"), "{err}");

        fs::create_dir_all(dir.join("ext_dir")).map_err(|e| e.to_string())?;
        write_file(&dir.join("ext_dir/m.dana"), "fn x() -> Int { 1 }\n")?;
        symlink(dir.join("ext_dir"), ws.join("linkdir")).map_err(|e| e.to_string())?;
        write_file(&ws.join("use_linkdir.dana"), "import \"linkdir/m.dana\"\n")?;
        let (ok, err) = run_check(&ws.join("use_linkdir.dana"))?;
        assert!(!ok);
        assert!(err.contains("E0101"), "{err}");
    }

    for (name, bad_path) in [
        ("trav.dana", "../outside.dana"),
        ("abs.dana", "/etc/passwd"),
        ("backslash.dana", "sub\\file.dana"),
        ("non_dana.dana", "notes.txt"),
        ("dot_dana.dana", ".dana"),
        ("dot_seg.dana", "./legit.dana"),
    ] {
        write_file(
            &ws.join(name),
            &format!("import \"{}\"\n", bad_path.replace('\\', "\\\\")),
        )?;
        let (ok, err) = run_check(&ws.join(name))?;
        assert!(!ok, "expected rejection for {bad_path}");
        assert!(err.contains("invalid import path"), "{bad_path}: {err}");
    }

    write_file(
        &ws.join("bad_source.dana"),
        "schema S { id: Int }\nsource s = file(\"a.csv\") as S\n",
    )?;
    write_file(&ws.join("entry_src.dana"), "import \"bad_source.dana\"\n")?;
    let (ok, err) = run_check(&ws.join("entry_src.dana"))?;
    assert!(!ok);
    assert!(err.contains("bad_source.dana:2:"), "{err}");
    assert!(err.contains("cannot declare source"), "{err}");
    assert!(err.contains("^^^"), "{err}");

    write_file(&ws.join("bad_sink.dana"), "sink out = stdout from rows\n")?;
    write_file(&ws.join("entry_sink.dana"), "import \"bad_sink.dana\"\n")?;
    let (ok, err) = run_check(&ws.join("entry_sink.dana"))?;
    assert!(!ok);
    assert!(err.contains("bad_sink.dana:1:"), "{err}");
    assert!(err.contains("cannot declare sink"), "{err}");

    write_file(
        &ws.join("bad_test.dana"),
        "test \"hidden\" { assert true }\n",
    )?;
    write_file(&ws.join("entry_test.dana"), "import \"bad_test.dana\"\n")?;
    let (ok, err) = run_check(&ws.join("entry_test.dana"))?;
    assert!(!ok);
    assert!(err.contains("bad_test.dana:1:"), "{err}");
    assert!(err.contains("cannot declare test"), "{err}");

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn mcp_worker_executes_multifile_imports_and_params_and_blocks_escapes() -> Result<(), String> {
    let dir = temp_dir("mcp_1d")?;
    let ws = dir.join("ws");
    fs::create_dir_all(&ws).map_err(|e| e.to_string())?;

    let pol_path = dir.join("dana.policy");
    let lock_path = dir.join("schema.lock");
    write_file(&pol_path, "allow read file \"items.csv\" []\n")?;
    write_file(
        &lock_path,
        "file \"items.csv\" {\n  row []\n  order []\n  id: bigint []\n  price: numeric []\n  key(.id)\n}\n",
    )?;

    write_file(
        &ws.join("lib/schema.dana"),
        r#"
param threshold: Decimal = 10.00
schema Item {
  id: Int
  price: Decimal
  key(.id)
}
"#,
    )?;
    write_file(
        &ws.join("lib/helpers.dana"),
        r#"
import "lib/schema.dana"
fn classify(p: Decimal) -> Text {
  let diff = p - threshold in
  if diff >= 10.00 { "high" } else if diff >= 0.00 { "ok" } else { "low" }
}
"#,
    )?;
    write_file(
        &ws.join("jobs/report.dana"),
        r#"
import "lib/schema.dana"
import "lib/helpers.dana"
source items = file("items.csv") as Item
pipeline classified = items.ok |> derive(band: classify(.price))
sink out = stdout from classified
test "mcp params" {
  fake_file(items, table {
    | id | price |
    | --- | --- |
    | 1 | 15.00 |
    | 2 | 25.00 |
  })
  assert table(classified) == table {
    | id | price | band |
    | --- | --- | --- |
    | 1 | 15.00 | "ok" |
    | 2 | 25.00 | "high" |
  }
}
"#,
    )?;
    write_file(
        &ws.join("jobs/bad_trav.dana"),
        "import \"../dana.policy\"\n",
    )?;
    write_file(
        &ws.join("jobs/bad_mod_src.dana"),
        "schema S { id: Int }\nsource s = file(\"items.csv\") as S\n",
    )?;
    write_file(
        &ws.join("jobs/use_bad_mod_src.dana"),
        "import \"jobs/bad_mod_src.dana\"\n",
    )?;
    #[cfg(unix)]
    {
        fs::hard_link(&pol_path, ws.join("jobs/pol_alias.dana")).map_err(|e| e.to_string())?;
        write_file(
            &ws.join("jobs/bad_alias.dana"),
            "import \"jobs/pol_alias.dana\"\n",
        )?;
    }

    let mut child = Command::new(dana_bin())
        .args([
            "mcp",
            "--workspace",
            ws.to_str().ok_or("utf8")?,
            "--policy",
            pol_path.to_str().ok_or("utf8")?,
            "--lock",
            lock_path.to_str().ok_or("utf8")?,
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;

    let requests = [
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#,
        r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#,
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"check","arguments":{"file":"jobs/report.dana"}}}"#,
        r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"check","arguments":{"file":"jobs/report.dana","params":{"threshold":"20.00"}}}}"#,
        r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"explain","arguments":{"file":"jobs/report.dana","params":{"threshold":"10.00"}}}}"#,
        r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"test","arguments":{"file":"jobs/report.dana","params":{"threshold":"10.00"}}}}"#,
        r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"test","arguments":{"file":"jobs/report.dana","params":{"threshold":"20.00"}}}}"#,
        r#"{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"check","arguments":{"file":"jobs/report.dana","params":{"threshold":20}}}}"#,
        r#"{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{"name":"check","arguments":{"file":"jobs/bad_trav.dana"}}}"#,
        r#"{"jsonrpc":"2.0","id":10,"method":"tools/call","params":{"name":"check","arguments":{"file":"jobs/use_bad_mod_src.dana"}}}"#,
    ];
    if let Some(mut stdin) = child.stdin.take() {
        for req in requests {
            writeln!(stdin, "{req}").map_err(|e| e.to_string())?;
        }
    }
    let output = child.wait_with_output().map_err(|e| e.to_string())?;
    assert!(
        output.status.success(),
        "mcp stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).map_err(|e| e.to_string())?;
    let replies: Vec<Json> = stdout
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(json::parse)
        .collect::<Result<Vec<_>, _>>()?;
    assert_eq!(replies.len(), 10);

    let Some(Json::Array(tools)) = replies[1]
        .obj_get("result")
        .and_then(|r| r.obj_get("tools"))
    else {
        return Err("missing tools list".into());
    };
    for t in tools {
        let name = t.obj_get("name").and_then(|v| match v {
            Json::String(s) => Some(s.as_str()),
            _ => None,
        });
        if matches!(name, Some("check" | "explain" | "test")) {
            let props = t
                .obj_get("inputSchema")
                .and_then(|s| s.obj_get("properties"))
                .ok_or("missing properties")?;
            assert!(
                props.obj_get("params").is_some(),
                "missing params schema on {name:?}"
            );
        }
    }

    let (chk1, err1) = extract_tool_text(&replies[2])?;
    assert!(!err1, "{chk1}");
    assert!(chk1.starts_with("ok (digest: "), "{chk1}");

    let (chk2, err2) = extract_tool_text(&replies[3])?;
    assert!(!err2, "{chk2}");
    assert!(chk2.starts_with("ok (digest: "), "{chk2}");
    assert_ne!(chk1, chk2, "MCP params must alter digest");

    let (exp_txt, exp_err) = extract_tool_text(&replies[4])?;
    assert!(!exp_err, "{exp_txt}");
    assert!(exp_txt.contains("sources:"), "{exp_txt}");

    let (tst_ok, tst_err) = extract_tool_text(&replies[5])?;
    assert!(!tst_err, "{tst_ok}");
    assert_eq!(tst_ok, "ok (1 passed)");

    let (tst_fail, tst_fail_err) = extract_tool_text(&replies[6])?;
    assert!(
        tst_fail_err,
        "threshold=20.00 should fail assertion expecting threshold=10.00"
    );
    assert!(tst_fail.contains("E0301"), "{tst_fail}");

    assert!(
        replies[7].obj_get("error").is_some(),
        "non-string param value must be RPC error"
    );

    let (trav_txt, trav_err) = extract_tool_text(&replies[8])?;
    assert!(trav_err);
    assert!(trav_txt.contains("invalid import path"), "{trav_txt}");
    assert!(
        !trav_txt.contains(&dir.display().to_string()),
        "host path leaked: {trav_txt}"
    );

    let (mod_src_txt, mod_src_err) = extract_tool_text(&replies[9])?;
    assert!(mod_src_err);
    assert!(
        mod_src_txt.contains("cannot declare source"),
        "{mod_src_txt}"
    );
    assert!(
        mod_src_txt.contains("jobs/bad_mod_src.dana:2:"),
        "{mod_src_txt}"
    );

    #[cfg(unix)]
    if ws.join("jobs/pol_alias.dana").exists() {
        let mut child2 = Command::new(dana_bin())
            .args([
                "mcp",
                "--workspace",
                ws.to_str().ok_or("utf8")?,
                "--policy",
                pol_path.to_str().ok_or("utf8")?,
                "--lock",
                lock_path.to_str().ok_or("utf8")?,
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| e.to_string())?;
        if let Some(mut stdin) = child2.stdin.take() {
            writeln!(
                stdin,
                r#"{{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{{"name":"check","arguments":{{"file":"jobs/bad_alias.dana"}}}}}}"#
            )
            .map_err(|e| e.to_string())?;
        }
        let out2 = child2.wait_with_output().map_err(|e| e.to_string())?;
        assert!(out2.status.success());
        let line = String::from_utf8(out2.stdout).map_err(|e| e.to_string())?;
        let resp = json::parse(line.trim())?;
        let (alias_txt, alias_err) = extract_tool_text(&resp)?;
        assert!(alias_err);
        assert!(
            alias_txt.contains("host-protected"),
            "hardlink to host policy must be blocked: {alias_txt}"
        );
    }

    let policy = parse_policy(b"allow read file \"items.csv\" []\n").map_err(|e| e.to_string())?;
    let lock = parse_lock(
        b"file \"items.csv\" {\n  row []\n  order []\n  id: bigint []\n  price: numeric []\n  key(.id)\n}\n",
    )
    .map_err(|e| e.to_string())?;
    let inproc_cfg = McpConfig::new(
        ws.clone(),
        policy,
        Some(lock),
        None,
        BTreeMap::new(),
        BTreeMap::new(),
    )?;
    let mut inproc_out = Vec::new();
    let req = r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"test","arguments":{"file":"jobs/report.dana","params":{"threshold":"10.00"}}}}"#;
    serve_stdio(
        &inproc_cfg,
        Cursor::new(format!("{req}\n").as_bytes()),
        &mut inproc_out,
    )?;
    let inproc_json = json::parse(
        std::str::from_utf8(&inproc_out)
            .map_err(|e| e.to_string())?
            .trim(),
    )?;
    let (txt, is_err) = extract_tool_text(&inproc_json)?;
    assert!(!is_err, "{txt}");
    assert_eq!(txt, "ok (1 passed)");

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
