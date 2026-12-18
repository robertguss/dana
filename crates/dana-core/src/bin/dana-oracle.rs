#![forbid(unsafe_code)]
use dana_core::{
    ir::{check::*, *},
    oracle::{
        self,
        observer::{
            deterministic_untrusted_handle, observe_released_with_handle, observe_with_handle,
            untrusted_handle,
        },
    },
};
use std::{ffi::OsString, io::Write, process::ExitCode};

fn parse_clearance(raw: &str) -> TagSet {
    if raw.is_empty() {
        Vec::new()
    } else {
        raw.split(',')
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .collect()
    }
}

fn parse_flags(rest: &[OsString]) -> Parsed<(OsString, TagSet, bool)> {
    let mut clearance = Vec::new();
    let mut det_handle = false;
    let mut i = 0;
    while i < rest.len() {
        if i + 1 == rest.len() {
            return Ok((rest[i].clone(), clearance, det_handle));
        }
        match rest[i].to_str() {
            Some("--det-handle") if !det_handle => {
                det_handle = true;
                i += 1;
            }
            Some("--clearance") => {
                let raw = rest
                    .get(i + 1)
                    .and_then(|s| s.to_str())
                    .ok_or(Code::Invalid)?;
                clearance = parse_clearance(raw);
                i += 2;
            }
            _ => return Err(Code::Invalid),
        }
    }
    Err(Code::Invalid)
}

fn run() -> Parsed<Vec<u8>> {
    let args: Vec<OsString> = std::env::args_os().skip(1).collect();
    let cmd = args.first().and_then(|s| s.to_str()).ok_or(Code::Invalid)?;
    let (path, clearance, det_handle) = parse_flags(args.get(1..).ok_or(Code::Invalid)?)?;
    let bytes = std::fs::read(path).map_err(|_| Code::Invalid)?;
    match cmd {
        "fmt" => {
            require(!det_handle && clearance.is_empty())?;
            decode::<Request>(&bytes)
                .map(|x| encode(&x))
                .or_else(|_| decode::<Program>(&bytes).map(|x| encode(&x)))
                .or_else(|_| decode::<Result>(&bytes).map(|x| encode(&x)))
        }
        "check" => {
            require(!det_handle && clearance.is_empty())?;
            if let Ok(r) = decode::<Request>(&bytes) {
                check(&r.program, Some(&r.context))?
            } else {
                check(&decode(&bytes)?, None)?
            }
            Ok(b"ok\n".to_vec())
        }
        "eval" => {
            require(!det_handle && clearance.is_empty())?;
            Ok(encode(&oracle::eval(decode(&bytes)?)))
        }
        "observe" => {
            let req: Request = decode(&bytes)?;
            let res = oracle::eval(req.clone());
            let h: &dyn Fn(&[u8]) -> String = if det_handle {
                &deterministic_untrusted_handle
            } else {
                &untrusted_handle
            };
            let tr = observe_with_handle(&req.program, &res, &clearance, true, h);
            Ok(tr.render().into_bytes())
        }
        "observe-released" => {
            let req: Request = decode(&bytes)?;
            let res = oracle::eval(req.clone());
            let h: &dyn Fn(&[u8]) -> String = if det_handle {
                &deterministic_untrusted_handle
            } else {
                &untrusted_handle
            };
            let tr =
                observe_released_with_handle(&req.program, &req.context, &res, &clearance, true, h);
            Ok(tr.render().into_bytes())
        }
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
