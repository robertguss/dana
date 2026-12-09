#![forbid(unsafe_code)]
use dana_core::{
    ir::{check::*, *},
    oracle,
};
use std::{io::Write, process::ExitCode};

fn run() -> Parsed<Vec<u8>> {
    let mut args = std::env::args_os().skip(1);
    let cmd = args.next().ok_or(Code::Invalid)?;
    let bytes = std::fs::read(args.next().ok_or(Code::Invalid)?).map_err(|_| Code::Invalid)?;
    require(args.next().is_none())?;
    match cmd.to_str() {
        Some("fmt") => decode::<Request>(&bytes)
            .map(|x| encode(&x))
            .or_else(|_| decode::<Program>(&bytes).map(|x| encode(&x)))
            .or_else(|_| decode::<Result>(&bytes).map(|x| encode(&x))),
        Some("check") => {
            if let Ok(r) = decode::<Request>(&bytes) {
                check(&r.program, Some(&r.context))?
            } else {
                check(&decode(&bytes)?, None)?
            }
            Ok(b"ok\n".to_vec())
        }
        Some("eval") => Ok(encode(&oracle::eval(decode(&bytes)?))),
        _ => Err(Code::Invalid),
    }
}
fn main() -> ExitCode {
    let bytes = run().unwrap_or_else(|e| encode(&Result::Error(e, bottom())));
    if std::io::stdout().write_all(&bytes).is_err() || bytes.starts_with(b"(error ") {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
