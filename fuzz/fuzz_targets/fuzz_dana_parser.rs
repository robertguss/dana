#![no_main]

use dana_core::frontend::{check_source, format_source, parse_source};
use dana_core::host::policy::Policy;
use dana_core::ir::pattern::{match_pattern, valid_pattern};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() > 64 * 1024 {
        return;
    }
    let _ = parse_source(data);
    let _ = format_source(data);
    let _ = check_source(data, &Policy::default(), None);
    if let Ok(text) = std::str::from_utf8(data)
        && text.len() <= 256
        && valid_pattern(text)
    {
        let _ = match_pattern(text, text);
    }
});
