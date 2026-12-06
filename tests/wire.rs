#![forbid(unsafe_code)]
use dana::ir::*;

#[test]
fn canonical_program() -> Parsed<()> {
    let bytes = include_str!("../docs/CORE-IR.md")
        .lines()
        .find(|l| l.starts_with("(dana-ir 2.0 "))
        .ok_or(Code::Invalid)?
        .to_owned()
        + "\n";
    let p = decode::<Program>(bytes.as_bytes())?;
    assert_eq!(encode(&p), bytes.as_bytes());
    for bad in [
        bytes.replace(" 2.0 ", " 2.1 "),
        bytes.replace(" 2.0 ", "  2.0 "),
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
    s.pop();
    s.pop();
    s.push('\n');
    assert!(decode::<Expr>(s.as_bytes()).is_err());
    Ok(())
}
