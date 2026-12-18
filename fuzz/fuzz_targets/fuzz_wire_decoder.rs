#![no_main]

use dana_core::ir::{Program, Request, Result as IrResult, decode, encode};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() > 128 * 1024 {
        return;
    }
    if let Ok(req) = decode::<Request>(data) {
        let rt = encode(&req);
        assert_eq!(decode::<Request>(&rt), Ok(req));
    }
    if let Ok(prog) = decode::<Program>(data) {
        let rt = encode(&prog);
        assert_eq!(decode::<Program>(&rt), Ok(prog));
    }
    if let Ok(res) = decode::<IrResult>(data) {
        let rt = encode(&res);
        assert_eq!(decode::<IrResult>(&rt), Ok(res));
    }
});
