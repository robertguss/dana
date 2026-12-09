#![forbid(unsafe_code)]
use dana_core::ir::*;

#[test]
fn executions() -> Parsed<()> {
    let mut lines = include_str!("../../../formal/DanaCore/witnesses.sexpr").lines();
    while let Some(input) = lines.next() {
        let expected = lines.next().ok_or(Code::Invalid)?;
        let request: Request = decode(format!("{input}\n").as_bytes())?;
        let result = dana_core::oracle::eval(request);
        assert_eq!(result.render(), expected);
    }
    Ok(())
}
