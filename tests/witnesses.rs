#![forbid(unsafe_code)]
use dana::ir::*;

#[test]
fn executions() -> Parsed<()> {
    let mut lines = include_str!("../formal/DanaCore/witnesses.sexpr").lines();
    while let Some(input) = lines.next() {
        let requests = lines.next().ok_or(Code::Invalid)?;
        let expected = lines.next().ok_or(Code::Invalid)?;
        let request: Request = decode(format!("{input}\n").as_bytes())?;
        let mut trace = vec![];
        let result = dana::oracle::eval(request, &mut trace);
        assert_eq!(result.render(), expected);
        assert_eq!(trace.render(), requests);
    }
    Ok(())
}
