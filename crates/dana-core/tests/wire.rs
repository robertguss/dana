#![forbid(unsafe_code)]
mod common;
#[path = "common/temp.rs"]
mod temp;
use common::repo_root;
use dana_core::ir::*;
use temp::TempDir;

#[test]
fn canonical_program() -> Parsed<()> {
    let bytes = include_str!("../../../docs/CORE-IR.md")
        .lines()
        .find(|l| l.starts_with("(dana-ir 2.1 "))
        .ok_or(Code::Invalid)?
        .to_owned()
        + "\n";
    let p = decode::<Program>(bytes.as_bytes())?;
    assert_eq!(encode(&p), bytes.as_bytes());
    for bad in [
        bytes.replace(" 2.1 ", " 2.0 "),
        bytes.replace(" 2.1 ", "  2.1 "),
        bytes.replace("\"ferpa\"", "\"pii\""),
        bytes.replace("\"ferpa\"", "\"z\""),
        bytes + "\n",
    ] {
        assert!(decode::<Program>(bad.as_bytes()).is_err())
    }
    Ok(())
}

#[test]
fn domains() {
    for bad in [
        "((int false) +1)",
        "((int false) 01)",
        "((int false) -0)",
        "((int false) none)",
        "((float false) \"8000000000000000\")",
        "((float false) \"7ff0000000000000\")",
        "((float false) \"7ff8000000000000\")",
        "((bytes false) \"FF\")",
        "((date false) -719163)",
        "((timestamp false) 253402300800000000)",
        "((decimal false) -170141183460469231731687303715884105728)",
        "((text false) \"\\u0061\")",
    ] {
        assert!(
            decode::<Value>(format!("{bad}\n").as_bytes()).is_err(),
            "{bad}"
        );
    }
    assert!(decode::<String>(b"\"\xff\"\n").is_err());
}
#[test]
fn deep_expression() -> Parsed<()> {
    let h = "(e (bool false) (() trusted) (() trusted) (current ()) ";
    let mut s = format!("{h}(un not ").repeat(20000);
    s.push_str(h);
    s.push_str("(lit ((bool false) true)))");
    s.push_str(&"))".repeat(20000));
    s.push('\n');
    let e = decode::<Expr>(s.as_bytes())?;
    assert_eq!(encode(&e), s.as_bytes());
    expr::check_expr(&e, &[])?;
    let mut copy = e.clone();
    expr::annotate(&mut copy, &[])?;
    assert_eq!(encode(&copy), s.as_bytes());
    assert_eq!(
        dana_core::oracle::scalar::eval_expr(&e, &[], &[])?.1,
        Payload::Bool(true)
    );
    s.pop();
    s.pop();
    s.push('\n');
    assert!(decode::<Expr>(s.as_bytes()).is_err());
    Ok(())
}

#[test]
fn malformed_messages_fail_identically() -> std::io::Result<()> {
    use std::{fs, process::Command};
    let p = include_str!("../../../docs/CORE-IR.md")
        .lines()
        .find(|s| s.starts_with("(dana-ir 2.1 "))
        .ok_or_else(|| std::io::Error::other("missing witness"))?;
    let dir = TempDir::new("wire")?;
    let path = dir.join("case.sexpr");
    let mut cases = vec![
        vec![0xff, 10],
        format!("{p}\r\n").into_bytes(),
        p.as_bytes().to_vec(),
        format!("{p}\n{p}\n").into_bytes(),
        format!("{}\n", p.replace("2.1", "2.0")).into_bytes(),
        format!("{}\n", p.replace("ferpa", "\\u0066erpa")).into_bytes(),
        format!("{}\n", p.replace("ferpa", "pii")).into_bytes(),
    ];
    let request = include_str!("../../../formal/DanaCore/witnesses.sexpr")
        .lines()
        .next()
        .ok_or_else(|| std::io::Error::other("missing request"))?;
    let literal =
        "(e (bool false) (() trusted) (() trusted) (current ()) (lit ((bool false) true)))";
    for op in [
        "(limit 0 18446744073709551616)".to_owned(),
        format!(
            r#"(summarize 0 () (("x" (percentile {literal} 170141183460469231731687303715884105728))))"#
        ),
        format!(
            r#"(summarize 0 () (("x" (percentile {literal} -170141183460469231731687303715884105728))))"#
        ),
        r#"(derive 0 (("x" (e (date false) (() trusted) (() trusted) (current ()) (lit ((date false) -719163))))))"#.to_owned(),
        r#"(derive 0 (("x" (e (date false) (() trusted) (() trusted) (current ()) (lit ((date false) 2932897))))))"#.to_owned(),
        r#"(derive 0 (("x" (e (timestamp false) (() trusted) (() trusted) (current ()) (lit ((timestamp false) -621355968000000001))))))"#.to_owned(),
        r#"(derive 0 (("x" (e (timestamp false) (() trusted) (() trusted) (current ()) (lit ((timestamp false) 253402300800000000))))))"#.to_owned(),
        r#"(derive 0 (("x" (e (float false) (() trusted) (() trusted) (current ()) (lit ((float false) "8000000000000000"))))))"#.to_owned(),
        r#"(derive 0 (("x" (e (float false) (() trusted) (() trusted) (current ()) (lit ((float false) "7ff0000000000000"))))))"#.to_owned(),
        r#"(derive 0 (("x" (e (float false) (() trusted) (() trusted) (current ()) (lit ((float false) "7ff8000000000000"))))))"#.to_owned(),
        r#"(derive 0 (("x" (e (bytes false) (() trusted) (() trusted) (current ()) (lit ((bytes false) "FF"))))))"#.to_owned(),
        r#"(derive 0 (("x" (e (bytes false) (() trusted) (() trusted) (current ()) (lit ((bytes false) "0"))))))"#.to_owned(),
        r#"(derive 0 (("x" (e (text false) (() trusted) (() trusted) (current ()) (lit ((text false) "\u0061"))))))"#.to_owned(),
    ] {
        cases.push(format!("{}\n", request.replacen("(read 0 ok)", &op, 1)).into_bytes());
    }
    let largest = format!(
        "{}\n",
        request.replacen("(read 0 ok)", "(limit 0 18446744073709551615)", 1)
    );
    fs::write(&path, &largest)?;
    let lean_bin = repo_root().join("formal/.lake/build/bin/danacore");
    let oracle_bin = std::path::PathBuf::from(env!("CARGO_BIN_EXE_dana-oracle"));
    for bin in [&lean_bin, &oracle_bin] {
        let out = Command::new(bin).arg("fmt").arg(&path).output()?;
        assert!(out.status.success());
        assert_eq!(out.stdout, largest.as_bytes());
    }
    for (op, value) in [
        ("rename 0", r#""old""#),
        ("derive 0", literal),
        ("summarize 0 ()", "(count)"),
        ("window 0 () ()", "(rank)"),
    ] {
        let pair = format!(r#"("x" {value})"#);
        let replacement = format!("({op} ({pair} {pair}))");
        cases.push(format!("{}\n", request.replacen("(read 0 ok)", &replacement, 1)).into_bytes());
    }
    cases.push(
        format!(
            "{}\n",
            request.replacen("(read 0 ok)", r#"(rename 0 (("x" "old") ("y" "old")))"#, 1)
        )
        .into_bytes(),
    );
    for i in (0..p.len()).step_by(7) {
        let mut malformed = format!("{p}\n").into_bytes();
        malformed.insert(i, 0xff);
        cases.push(malformed);
    }
    for bytes in cases {
        fs::write(&path, bytes)?;
        for bin in [&lean_bin, &oracle_bin] {
            for cmd in ["fmt", "check", "eval"] {
                let out = Command::new(bin).arg(cmd).arg(&path).output()?;
                assert_eq!(out.status.code(), Some(1), "{} {cmd}", bin.display());
                assert_eq!(
                    out.stdout,
                    b"(error 2.1 invalid (() trusted))\n",
                    "{} {cmd}",
                    bin.display()
                );
            }
        }
    }
    Ok(())
}

#[test]
fn slice1c_wire_roundtrip_and_rejections() -> std::io::Result<()> {
    use std::{fs, process::Command};
    let request = include_str!("../../../formal/DanaCore/witnesses.sexpr")
        .lines()
        .next()
        .ok_or_else(|| std::io::Error::other("missing request"))?;
    let dir = TempDir::new("wire-1c")?;
    let path = dir.join("case.sexpr");
    let lean_bin = repo_root().join("formal/.lake/build/bin/danacore");
    let oracle_bin = std::path::PathBuf::from(env!("CARGO_BIN_EXE_dana-oracle"));

    let t = |s: &str| {
        format!(
            r#"(e (text false) (() trusted) (() trusted) (current ()) (lit ((text false) "{s}")))"#
        )
    };
    let i = |n: i64| {
        format!("(e (int false) (() trusted) (() trusted) (current ()) (lit ((int false) {n})))")
    };
    let valid_exprs = [
        format!(
            "(e (text false) (() trusted) (() trusted) (current ()) (ter replace {} {} {}))",
            t("abc"),
            t("b"),
            t("z")
        ),
        format!(
            "(e (text false) (() trusted) (() trusted) (current ()) (ter slice {} {} {}))",
            t("abc"),
            i(0),
            i(2)
        ),
        format!(
            "(e (text true) (() trusted) (() trusted) (current ()) (ter split {} {} {}))",
            t("a,b"),
            t(","),
            i(1)
        ),
        format!(
            "(e (int true) (() trusted) (() trusted) (current ()) (un try-parse-int {}))",
            t("42")
        ),
        format!(
            "(e (bool false) (() trusted) (() trusted) (current ()) (bin starts-with {} {}))",
            t("abc"),
            t("a")
        ),
        format!(
            "(e (int false) (() trusted) (() trusted) (current ()) (bin mod {} {}))",
            i(7),
            i(3)
        ),
    ];
    for expr_s in &valid_exprs {
        let msg = format!("{expr_s}\n");
        let parsed = decode::<Expr>(msg.as_bytes()).map_err(|_| std::io::Error::other("decode"))?;
        assert_eq!(encode(&parsed), msg.as_bytes());
    }

    for mode in ["reject", "ignore", "quarantine"] {
        let req = format!(
            "{}\n",
            request.replacen(
                r#"(file "source.jsonl" reject)"#,
                &format!(r#"(file "source.jsonl" {mode})"#),
                1
            )
        );
        fs::write(&path, &req)?;
        for bin in [&lean_bin, &oracle_bin] {
            let out = Command::new(bin).arg("fmt").arg(&path).output()?;
            assert!(out.status.success(), "{} fmt {mode}", bin.display());
            assert_eq!(out.stdout, req.as_bytes());
        }
    }

    let bad_cases = [
        format!(
            "{}\n",
            request.replacen(
                r#"(file "source.jsonl" reject)"#,
                r#"(file "source.jsonl")"#,
                1
            )
        ),
        format!(
            "{}\n",
            request.replacen(
                r#"(file "source.jsonl" reject)"#,
                r#"(file "source.jsonl" drop)"#,
                1
            )
        ),
        format!(
            "{}\n",
            request.replacen(
                "(read 0 ok)",
                &format!(
                    r#"(derive 0 (("x" (e (text false) (() trusted) (() trusted) (current ()) (ter unknown {} {} {})))))"#,
                    t("a"),
                    t("b"),
                    t("c")
                ),
                1
            )
        ),
        format!(
            "{}\n",
            request.replacen(
                "(read 0 ok)",
                &format!(
                    r#"(derive 0 (("x" (e (text false) (() trusted) (() trusted) (current ()) (ter replace {} {})))))"#,
                    t("a"),
                    t("b")
                ),
                1
            )
        ),
        format!(
            "{}\n",
            request.replacen(
                "(read 0 ok)",
                &format!(
                    r#"(derive 0 (("x" (e (text false) (() trusted) (() trusted) (current ()) (ter replace {} {} {} {})))))"#,
                    t("a"),
                    t("b"),
                    t("c"),
                    t("d")
                ),
                1
            )
        ),
        format!(
            "{}\n",
            request.replacen(
                "(read 0 ok)",
                &format!(
                    r#"(derive 0 (("x" (e (int true) (() trusted) (() trusted) (current ()) (un try-parse-bogus {})))))"#,
                    t("1")
                ),
                1
            )
        ),
    ];
    for bad in bad_cases {
        fs::write(&path, bad)?;
        for bin in [&lean_bin, &oracle_bin] {
            for cmd in ["fmt", "check", "eval"] {
                let out = Command::new(bin).arg(cmd).arg(&path).output()?;
                assert_eq!(out.status.code(), Some(1), "{} {cmd}", bin.display());
                assert_eq!(
                    out.stdout,
                    b"(error 2.1 invalid (() trusted))\n",
                    "{} {cmd}",
                    bin.display()
                );
            }
        }
    }
    Ok(())
}
