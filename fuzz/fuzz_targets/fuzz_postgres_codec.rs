#![no_main]

use dana_core::ir::{Base, ScalarTy};
use dana_exec::db::postgres::admission::pg_check_proves_float_finite;
use dana_exec::db::postgres::codec::{
    decode_binary_numeric, decode_binary_numeric_i64, decode_pg_cell,
};
use libfuzzer_sys::fuzz_target;
use std::collections::BTreeSet;

const OIDS: [u32; 16] = [
    16, 17, 20, 21, 23, 25, 700, 701, 1042, 1043, 1082, 1114, 1184, 1186, 1700, 2950,
];

const BASES: [Base; 9] = [
    Base::Int,
    Base::Decimal,
    Base::Float,
    Base::Bool,
    Base::Text,
    Base::Bytes,
    Base::Date,
    Base::Timestamp,
    Base::Duration,
];

fuzz_target!(|data: &[u8]| {
    if data.len() < 2 || data.len() > 64 * 1024 {
        return;
    }
    let oid = OIDS[usize::from(data[0]) % OIDS.len()];
    let base = BASES[usize::from(data[1] >> 2) % BASES.len()];
    let nullable = (data[1] & 1) != 0;
    let format_code = i16::from((data[1] >> 1) & 1);
    let body = &data[2..];
    let _ = decode_pg_cell(oid, format_code, Some(body), "c", ScalarTy { base, nullable });
    let _ = decode_binary_numeric(body);
    let _ = decode_binary_numeric_i64(body);
    if let Ok(expr) = std::str::from_utf8(body) {
        let mut checks = BTreeSet::new();
        checks.insert(expr.to_owned());
        let _ = pg_check_proves_float_finite("x", &checks);
    }
});
