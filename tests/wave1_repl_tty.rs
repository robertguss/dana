use std::fs;
use std::io::Cursor;
use std::path::PathBuf;

use dana::base::SourceMap;
use dana::check::{check_resolved_with_lock, resolve_module_in_dir};
use dana::ffi::tty::{KeyEvent, read_key_event};
use dana::repl::editor::{LineEditor, ReadLineResult, load_history, save_history};
use dana::repl::{ReplConfig, ReplOutput, ReplSession};
use dana::syntax::{format_module, parse_module};

type TestResult = Result<(), String>;

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dana_w12_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    assert!(fs::create_dir_all(&dir).is_ok());
    dir
}

fn key(bytes: &[u8]) -> Option<KeyEvent> {
    read_key_event(&mut Cursor::new(bytes)).ok()
}

fn expect_info(res: ReplOutput) -> Result<String, String> {
    match res {
        ReplOutput::Info(s) => Ok(s),
        other => Err(format!("expected Info, got {other:?}")),
    }
}

fn expect_value(res: ReplOutput) -> Result<(String, Vec<String>), String> {
    match res {
        ReplOutput::Value {
            rendered, stdout, ..
        } => Ok((rendered, stdout)),
        other => Err(format!("expected Value, got {other:?}")),
    }
}

#[test]
fn ansi_and_utf8_key_decoding() {
    assert_eq!(key(b"a"), Some(KeyEvent::Char('a')));
    assert_eq!(key("é".as_bytes()), Some(KeyEvent::Char('é')));
    assert_eq!(key(b"\r"), Some(KeyEvent::Enter));
    assert_eq!(key(b"\x7f"), Some(KeyEvent::Backspace));
    assert_eq!(key(b"\x1b[A"), Some(KeyEvent::Up));
    assert_eq!(key(b"\x1b[B"), Some(KeyEvent::Down));
    assert_eq!(key(b"\x1b[C"), Some(KeyEvent::Right));
    assert_eq!(key(b"\x1b[D"), Some(KeyEvent::Left));
    assert_eq!(key(b"\x1b[3~"), Some(KeyEvent::Delete));
    assert_eq!(key(b"\x1b[Z"), Some(KeyEvent::BackTab));
    assert_eq!(key(b"\x1bOH"), Some(KeyEvent::Home));
    assert_eq!(key(b"\x01"), Some(KeyEvent::CtrlA));
    assert_eq!(key(b"\x03"), Some(KeyEvent::CtrlC));
}

#[test]
fn line_editor_editing_history_cancel_and_completion() {
    let mut input = Cursor::new(b"abc\x1b[D\x1b[DXY\r".to_vec());
    let mut out = Vec::new();
    let mut ed = LineEditor::new();
    let r = ed
        .read_line_events(&mut input, &mut out, "> ", |_, _| Vec::new())
        .unwrap();
    assert!(matches!(r, ReadLineResult::Line(s) if s == "aXYbc"));

    let mut input = Cursor::new(b"draft\x1b[A\x1b[B\x03".to_vec());
    let mut out = Vec::new();
    let r = ed
        .read_line_events(&mut input, &mut out, "> ", |_, _| Vec::new())
        .unwrap();
    assert!(matches!(r, ReadLineResult::Interrupted));

    let mut input = Cursor::new(b":he\t\r".to_vec());
    let mut out = Vec::new();
    let r = ed
        .read_line_events(&mut input, &mut out, "> ", |_, _| vec![":help".to_string()])
        .unwrap();
    assert!(matches!(r, ReadLineResult::Line(s) if s == ":help"));

    let mut input = Cursor::new(b"t |> filter(.em\t)\r".to_vec());
    let mut out = Vec::new();
    let r = ed
        .read_line_events(&mut input, &mut out, "> ", |_, _| {
            vec![".email".to_string()]
        })
        .unwrap();
    assert!(matches!(r, ReadLineResult::Line(s) if s == "t |> filter(.email)"));
}

#[test]
fn history_round_trip() {
    let p = std::env::temp_dir().join(format!("dana_hist_test_{}", std::process::id()));
    save_history(&p, &["one".to_string(), "two".to_string()]).unwrap();
    assert_eq!(load_history(&p), vec!["one".to_string(), "two".to_string()]);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(
            std::fs::metadata(&p).unwrap().permissions().mode() & 0o777,
            0o600
        );
    }
    let _ = std::fs::remove_file(p);
}

#[test]
fn repl_incremental_cache_prevents_replay_and_preserves_privacy() -> TestResult {
    let dir = temp_dir("cache");
    let csv = dir.join("users.csv");
    fs::write(
        &csv,
        "id,email,amount\n1,alice@example.com,10\n2,bob@example.com,20\n3,carol@example.com,30\n4,dave@example.com,40\n",
    )
    .map_err(|e| e.to_string())?;

    let cfg = ReplConfig {
        work_dir: dir.clone(),
        ..ReplConfig::default()
    };
    let mut session = ReplSession::new(cfg).map_err(|e| format!("{e:?}"))?;

    expect_info(
        session.eval_input(
            "fn emit_once(c: Console) : Int\n  c.print(\"SIDE_EFFECT_ONCE\")\n  42\nend",
        ),
    )?;
    let (rendered, stdout) = expect_value(session.eval_input("var x = emit_once(console)"))?;
    assert_eq!(rendered, "42");
    assert_eq!(stdout, vec!["SIDE_EFFECT_ONCE".to_string()]);
    assert_eq!(session.cached_var_count(), 1);

    let (rendered, stdout) = expect_value(session.eval_input("x + 8"))?;
    assert_eq!(rendered, "50");
    assert!(
        stdout.is_empty(),
        "cached binding must not replay prior side effects: {stdout:?}"
    );

    let (rendered, stdout) = expect_value(session.eval_input("x = x + 1"))?;
    assert_eq!(rendered, "43");
    assert!(stdout.is_empty());

    let (rendered, _) = expect_value(session.eval_input("x"))?;
    assert_eq!(rendered, "43");

    let (rendered, _) = expect_value(session.eval_input("u = untyped.read_csv(\"users.csv\")"))?;
    assert!(rendered.contains("[REDACTED:pii]"));
    assert!(!rendered.contains("alice@example.com"));
    assert!(session.cached_var_count() >= 2);

    let (rendered, _) = expect_value(session.eval_input("u |> where(.amount >= 20)"))?;
    assert!(rendered.contains("[REDACTED:pii]"));
    assert!(!rendered.contains("bob@example.com"));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn repl_completion_meta_commands_and_graduate() -> TestResult {
    let dir = temp_dir("meta");
    let csv = dir.join("orders.csv");
    fs::write(
        &csv,
        "id,email,amount\n1,a@example.com,10\n2,b@example.com,20\n3,c@example.com,30\n4,d@example.com,40\n5,e@example.com,50\n",
    )
    .map_err(|e| e.to_string())?;

    let cfg = ReplConfig {
        work_dir: dir.clone(),
        ..ReplConfig::default()
    };
    let mut session = ReplSession::new(cfg.clone()).map_err(|e| format!("{e:?}"))?;

    assert!(
        session
            .complete(":gr", 3)
            .contains(&":graduate".to_string())
    );
    assert!(
        session
            .complete("orders |> whe", 13)
            .contains(&"where".to_string())
    );

    expect_value(session.eval_input("orders = untyped.read_csv(\"orders.csv\")"))?;

    let col_cands = session.complete("orders |> where(.em", 19);
    assert_eq!(col_cands, vec![".email".to_string()]);

    let msg = expect_info(session.eval_input(":rows 2"))?;
    assert!(msg.contains('2'));
    let (rendered, _) = expect_value(session.eval_input("orders"))?;
    assert!(rendered.contains("... (3 more rows)"));
    assert!(rendered.contains("(5 rows, 3 cols)"));

    let (rendered, _) = expect_value(session.eval_input(":time 1 + 2"))?;
    assert!(rendered.contains('3'));
    assert!(rendered.contains("ms]"));

    expect_value(session.eval_input("big = orders |> where(.amount >= 30)"))?;

    let grad_path = dir.join("orders_report.dana");
    let msg = expect_info(session.eval_input(&format!(":graduate {}", grad_path.display())))?;
    assert!(msg.contains("graduated"));
    let grad_src = fs::read_to_string(&grad_path).map_err(|e| e.to_string())?;
    let mut sm = SourceMap::new();
    let fid = sm.add_file(grad_path.display().to_string(), grad_src.clone());
    let parsed = parse_module(fid, &grad_src).map_err(|d| format!("parse failed: {d:?}"))?;
    assert_eq!(
        format_module(&parsed),
        grad_src,
        "graduated script must be canonically formatted:\n{grad_src}"
    );
    let resolved = resolve_module_in_dir(fid, parsed, Some(&dir), None, &mut sm)
        .map_err(|d| format!("resolve failed: {d:?}"))?;
    let _checked = check_resolved_with_lock(&resolved, &sm, None)
        .map_err(|d| format!("check failed: {d:?}\n{grad_src}"))?;

    let transcript = dir.join("session.dana.repl");
    expect_info(session.eval_input(&format!(":save {}", transcript.display())))?;

    let msg = expect_info(session.eval_input(":undo"))?;
    assert!(msg.contains("undid"));
    assert!(matches!(session.eval_input("big"), ReplOutput::Error(_)));

    let mut fresh = ReplSession::new(cfg).map_err(|e| format!("{e:?}"))?;
    let msg = expect_info(fresh.eval_input(&format!(":load {}", transcript.display())))?;
    assert!(msg.contains("loaded 2"));
    let (rendered, _) = expect_value(fresh.eval_input("big"))?;
    assert!(rendered.contains("(3 rows, 3 cols)"));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
