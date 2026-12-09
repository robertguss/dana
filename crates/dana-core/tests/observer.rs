#![forbid(unsafe_code)]

use dana_core::ir::*;
use dana_core::oracle::observer::render;

fn fixture() -> Parsed<Request> {
    let input = include_str!("../../../formal/DanaCore/witnesses.sexpr")
        .lines()
        .next()
        .ok_or(Code::Invalid)?;
    decode(format!("{input}\n").as_bytes())
}

#[test]
fn filter_before_sorting_or_hashing() -> Parsed<()> {
    let mut t = fixture()?.program.sources.remove(0).ty.1;
    let ty = ScalarTy::optional(Base::Text);
    t.fields[0].ty = ty;
    t.fields[0].label = Label {
        tags: vec![],
        trust: Trust::Untrusted,
    };
    t.order.tags = vec!["health".into()];
    let mut private = t.fields[0].clone();
    private.name = "private".into();
    private.label.tags = vec!["pii".into()];
    t.fields.push(private);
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
    t.membership.tags = vec!["health".into()];
    assert_eq!(render(&t, &vec![], &vec![], true), None);
    assert_eq!(render(&t, &rows, &vec![], true), None);
    Ok(())
}
