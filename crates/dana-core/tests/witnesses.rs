#![forbid(unsafe_code)]
mod common;
use common::repo_root;
use dana_core::ir::*;
use std::process::Command;

#[test]
fn executions() -> Parsed<()> {
    let mut lines = include_str!("../../../formal/DanaCore/witnesses.sexpr").lines();
    let mut count = 0usize;
    while let Some(input) = lines.next() {
        let expected = lines.next().ok_or(Code::Invalid)?;
        let request: Request = decode(format!("{input}\n").as_bytes())?;
        let result = dana_core::oracle::eval(request);
        assert_eq!(result.render(), expected);
        count += 1;
    }
    assert_eq!(count, 32);

    let root = repo_root();
    let lean_bin = root.join("formal/.lake/build/bin/danacore");
    let witnesses = root.join("formal/DanaCore/witnesses.sexpr");
    let out = Command::new(&lean_bin)
        .arg("witnesses")
        .arg(&witnesses)
        .output()
        .map_err(|_| Code::Invalid)?;
    assert!(
        out.status.success(),
        "danacore witnesses failed: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"ok\n");
    Ok(())
}
