#![forbid(unsafe_code)]

pub mod sqlite;

pub fn quote_sql_ident(ident: &str) -> Result<String, String> {
    if ident.is_empty() || ident.contains('\0') {
        return Err("invalid SQL identifier".into());
    }
    let mut out = String::with_capacity(ident.len() + 2);
    out.push('"');
    for ch in ident.chars() {
        if ch == '"' {
            out.push('"');
        }
        out.push(ch);
    }
    out.push('"');
    Ok(out)
}
