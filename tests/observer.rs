#![forbid(unsafe_code)]

use dana::ir::*;
use dana::oracle::observer::render;

fn fixture() -> Parsed<Request> {
    let input = include_str!("../formal/DanaCore/witnesses.sexpr")
        .lines()
        .next()
        .ok_or(Code::Invalid)?;
    decode(format!("{input}\n").as_bytes())
}

#[test]
fn filter_before_sorting_or_hashing() -> Parsed<()> {
    let mut t = fixture()?.0.1.remove(0).1.1;
    let ty = ScalarTy(Base::Text, true);
    t.0[0].1 = ty;
    t.0[0].2 = Label(vec![], Trust::Untrusted);
    t.2.0 = vec!["health".into()];
    let mut private = t.0[0].clone();
    private.0 = "private".into();
    private.2.0 = vec!["pii".into()];
    t.0.push(private);
    let null = Value(ty, Payload::None);
    let text = Value(ty, Payload::Text("abc".into()));
    let rows = vec![
        vec![null.clone(), text.clone()],
        vec![text.clone(), null.clone()],
        vec![text, null],
    ];
    let visible = render(&t, &rows, &vec![], true).ok_or(Code::Invalid)?;
    let handle = r#"("[UNTRUSTED_TEXT:sha256:ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad:len=3]" "[REDACTED:pii]")"#;
    assert_eq!(
        visible,
        vec![handle, handle, r#"(((text true) none) "[REDACTED:pii]")"#]
    );
    t.1.0 = vec!["health".into()];
    assert_eq!(render(&t, &vec![], &vec![], true), None);
    assert_eq!(render(&t, &rows, &vec![], true), None);
    Ok(())
}
