#![forbid(unsafe_code)]
use super::lock::{ColLock, DbEngine, DbSection, EntryLock, NativeType, SchemaLock};
use super::{HostError, Scanner, has_no_controls, is_supported_file_pattern, validate_source_utf8};
use crate::ir::{Trust, Wire, quote};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn parse_lock(bytes: &[u8]) -> Result<SchemaLock, HostError> {
    let text = validate_source_utf8(bytes).map_err(|off| {
        HostError::new(
            0,
            format!("invalid UTF-8 or forbidden scalar at byte {off}"),
        )
    })?;
    let mut s = Scanner::new(text, 1);
    let mut lock = SchemaLock::default();
    let mut section_stage: u8 = 0;
    let mut prev_db: Option<String> = None;
    let mut prev_file: Option<String> = None;

    loop {
        s.skip_ws();
        if s.is_eof() {
            break;
        }
        match s.read_ident()? {
            "database" => {
                if section_stage > 0 {
                    return Err(HostError::new(
                        s.line,
                        "database sections must precede file entries",
                    ));
                }
                let (db_name, section) = parse_database_section(&mut s, &mut prev_db)?;
                lock.databases.insert(db_name, section);
            }
            "file" => {
                section_stage = 1;
                let (path, entry) = parse_file_entry(&mut s, &mut prev_file)?;
                lock.files.insert(path, entry);
            }
            other => {
                return Err(HostError::new(
                    s.line,
                    format!("unexpected top-level lock token '{other}'"),
                ));
            }
        }
    }
    Ok(lock)
}

fn parse_database_section(
    s: &mut Scanner<'_>,
    prev_db: &mut Option<String>,
) -> Result<(String, DbSection), HostError> {
    need_space(s)?;
    let db_name = s.read_ident()?.to_owned();
    if let Some(prev) = prev_db.as_ref()
        && quote(prev) >= quote(&db_name)
    {
        return Err(HostError::new(
            s.line,
            "database sections must be strictly sorted by name",
        ));
    }
    *prev_db = Some(db_name.clone());
    need_space(s)?;
    let engine = match s.read_ident()? {
        "postgres" => DbEngine::Postgres,
        "sqlite" => DbEngine::Sqlite,
        other => {
            return Err(HostError::new(
                s.line,
                format!("expected postgres or sqlite, got '{other}'"),
            ));
        }
    };
    let mut tables = BTreeMap::new();
    let mut prev_table: Option<String> = None;
    loop {
        s.skip_ws();
        if !starts_with_word(s.rest(), "table") {
            break;
        }
        let _ = s.read_ident()?;
        need_space(s)?;
        let tbl_name = s.read_string()?;
        if !has_no_controls(&tbl_name) {
            return Err(HostError::new(s.line, "invalid table name in lock"));
        }
        if let Some(prev) = &prev_table
            && quote(prev) >= quote(&tbl_name)
        {
            return Err(HostError::new(
                s.line,
                "database table entries must be strictly sorted by name",
            ));
        }
        prev_table = Some(tbl_name.clone());
        let entry = parse_entry_block(s, Some(engine))?;
        tables.insert(tbl_name, entry);
    }
    if tables.is_empty() {
        return Err(HostError::new(
            s.line,
            "database section must contain at least one table",
        ));
    }
    Ok((db_name, DbSection { engine, tables }))
}

fn parse_file_entry(
    s: &mut Scanner<'_>,
    prev_file: &mut Option<String>,
) -> Result<(String, EntryLock), HostError> {
    need_space(s)?;
    let path = s.read_string()?;
    if !is_supported_file_pattern(&path) {
        return Err(HostError::new(
            s.line,
            "invalid or unsupported relative file path in lock",
        ));
    }
    if let Some(prev) = prev_file.as_ref()
        && quote(prev) >= quote(&path)
    {
        return Err(HostError::new(
            s.line,
            "file entries must be strictly sorted by path",
        ));
    }
    *prev_file = Some(path.clone());
    let entry = parse_entry_block(s, None)?;
    Ok((path, entry))
}

fn starts_with_word(rest: &str, word: &str) -> bool {
    rest.strip_prefix(word).is_some_and(|after| {
        after
            .as_bytes()
            .first()
            .is_none_or(|b| !b.is_ascii_alphanumeric() && *b != b'_')
    })
}

fn need_space(s: &mut Scanner<'_>) -> Result<(), HostError> {
    let before = s.pos;
    s.skip_hspace();
    if s.pos == before {
        Err(HostError::new(s.line, "expected whitespace"))
    } else {
        Ok(())
    }
}

enum EntryItem {
    Key(Vec<String>),
    Column(String),
}

fn parse_entry_item_head(
    s: &mut Scanner<'_>,
    columns: &[ColLock],
    in_keys: bool,
) -> Result<EntryItem, HostError> {
    if s.peek_byte() == Some(b'"') {
        let raw = s.read_string()?;
        if !has_no_controls(&raw) {
            return Err(HostError::new(
                s.line,
                "column name cannot be empty or contain control characters",
            ));
        }
        if in_keys {
            return Err(HostError::new(
                s.line,
                "column declarations cannot follow key tuples",
            ));
        }
        return Ok(EntryItem::Column(raw));
    }
    let ident = s.read_ident()?;
    let is_key = ident == "key" && {
        let mut look = Scanner::new(s.rest(), s.line);
        look.skip_ws();
        look.peek_byte() == Some(b'(')
    };
    if is_key {
        s.skip_ws();
        return Ok(EntryItem::Key(parse_key_tuple(s, columns)?));
    }
    if in_keys {
        return Err(HostError::new(
            s.line,
            "column declarations cannot follow key tuples",
        ));
    }
    Ok(EntryItem::Column(ident.to_owned()))
}

fn parse_entry_block(
    s: &mut Scanner<'_>,
    engine: Option<DbEngine>,
) -> Result<EntryLock, HostError> {
    s.skip_ws();
    s.expect_byte(b'{')?;
    s.skip_ws();
    if s.read_ident()? != "row" {
        return Err(HostError::new(s.line, "expected 'row' floor in lock entry"));
    }
    s.skip_ws();
    let (row, row_trust) = parse_axis_floor(s)?;
    s.skip_ws();
    if s.read_ident()? != "order" {
        return Err(HostError::new(
            s.line,
            "expected 'order' floor in lock entry",
        ));
    }
    s.skip_ws();
    let (order, order_trust) = parse_axis_floor(s)?;

    let mut columns = Vec::new();
    let mut seen_cols = BTreeSet::new();
    let mut keys = Vec::new();
    let mut prev_key_wire: Option<String> = None;
    let mut in_keys = false;

    loop {
        s.skip_ws();
        if s.eat_byte(b'}') {
            break;
        }
        match parse_entry_item_head(s, &columns, in_keys)? {
            EntryItem::Key(key) => {
                in_keys = true;
                let rendered = key.render();
                if let Some(prev) = &prev_key_wire
                    && prev >= &rendered
                {
                    return Err(HostError::new(
                        s.line,
                        "key tuples must be strictly sorted by encoded name sequence",
                    ));
                }
                prev_key_wire = Some(rendered);
                keys.push(key);
            }
            EntryItem::Column(col_name) => {
                if !seen_cols.insert(col_name.clone()) {
                    return Err(HostError::new(
                        s.line,
                        format!("duplicate column '{col_name}' in lock entry"),
                    ));
                }
                s.skip_ws();
                s.expect_byte(b':')?;
                s.skip_ws();
                let native_type = parse_native_type(s, engine)?;
                s.skip_hspace();
                let nullable = s.eat_byte(b'?');
                s.skip_ws();
                columns.push(parse_col_attrs(s, col_name, native_type, nullable)?);
            }
        }
    }

    if columns.is_empty() {
        return Err(HostError::new(
            s.line,
            "lock entry must declare at least one column",
        ));
    }

    Ok(EntryLock {
        row,
        row_trust,
        order,
        order_trust,
        columns,
        keys,
    })
}

fn is_host_attr(s: &str) -> bool {
    matches!(s, "trusted" | "untrusted" | "person_id" | "non_additive")
}

fn parse_axis_floor(s: &mut Scanner<'_>) -> Result<(Vec<String>, Trust), HostError> {
    s.expect_byte(b'[')?;
    s.skip_ws();
    let mut tags = Vec::new();
    let mut trust = Trust::Trusted;
    let mut seen_untrusted = false;
    if s.eat_byte(b']') {
        return Ok((tags, trust));
    }
    loop {
        s.skip_ws();
        let tag = s.read_ident()?.to_owned();
        if tag == "untrusted" {
            if seen_untrusted {
                return Err(HostError::new(
                    s.line,
                    "duplicate 'untrusted' in row/order floor",
                ));
            }
            seen_untrusted = true;
            trust = Trust::Untrusted;
        } else if is_host_attr(&tag) {
            return Err(HostError::new(
                s.line,
                format!("host attribute '{tag}' is not valid in row/order floor"),
            ));
        } else {
            if seen_untrusted {
                return Err(HostError::new(
                    s.line,
                    "host attribute 'untrusted' must appear last in row/order floor",
                ));
            }
            if let Some(prev) = tags.last()
                && quote(prev) >= quote(&tag)
            {
                return Err(HostError::new(
                    s.line,
                    "lock tags must be sorted without duplicates",
                ));
            }
            tags.push(tag);
        }
        s.skip_ws();
        if s.eat_byte(b',') {
            continue;
        }
        if s.eat_byte(b']') {
            return Ok((tags, trust));
        }
        return Err(HostError::new(s.line, "expected ',' or ']' in tag list"));
    }
}

fn check_engine_native_type(
    line: usize,
    engine: Option<DbEngine>,
    nt: NativeType,
) -> Result<(), HostError> {
    let msg = match (engine, nt) {
        (Some(DbEngine::Postgres), NativeType::Blob) => {
            "native type 'blob' is not valid in postgres lock entry (use 'bytea')"
        }
        (Some(DbEngine::Sqlite), NativeType::Bytea) => {
            "native type 'bytea' is not valid in sqlite lock entry (use 'blob')"
        }
        (Some(DbEngine::Sqlite) | None, NativeType::Smallint) => {
            "native type 'smallint' is only valid in postgres lock entries"
        }
        (Some(DbEngine::Sqlite) | None, NativeType::Uuid) => {
            "native type 'uuid' is only valid in postgres lock entries"
        }
        (Some(DbEngine::Sqlite) | None, NativeType::Bpchar) => {
            "native type 'bpchar' is only valid in postgres lock entries"
        }
        (Some(DbEngine::Sqlite) | None, NativeType::Timestamp) => {
            "native type 'timestamp' is only valid in postgres lock entries"
        }
        _ => return Ok(()),
    };
    Err(HostError::new(line, msg))
}

fn parse_pg_type_modifier_args(
    s: &mut Scanner<'_>,
    nt: NativeType,
) -> Result<NativeType, HostError> {
    let sized = match nt {
        NativeType::Numeric => {
            s.skip_hspace();
            let precision = s.read_pos_usize()?;
            s.skip_hspace();
            s.expect_byte(b',')?;
            let scale = read_pg_type_modifier(s)?;
            if precision > 1000 || !(-1000..=1000).contains(&scale) {
                return Err(HostError::new(
                    s.line,
                    "PostgreSQL numeric modifier out of range",
                ));
            }
            NativeType::NumericSized {
                precision: precision as u16,
                scale,
            }
        }
        NativeType::Timestamptz | NativeType::Timestamp => {
            let precision = read_pg_type_modifier(s)?;
            if !(0..=6).contains(&precision) {
                return Err(HostError::new(
                    s.line,
                    "PostgreSQL timestamp precision out of range",
                ));
            }
            if nt == NativeType::Timestamptz {
                NativeType::TimestamptzSized(precision as u8)
            } else {
                NativeType::TimestampSized(precision as u8)
            }
        }
        NativeType::Text | NativeType::Bpchar => {
            s.skip_hspace();
            let max_len = s.read_pos_usize()?;
            if max_len > 10_485_760 {
                let kind = if nt == NativeType::Text {
                    "text"
                } else {
                    "bpchar"
                };
                return Err(HostError::new(
                    s.line,
                    format!("PostgreSQL {kind} length modifier out of range"),
                ));
            }
            if nt == NativeType::Text {
                NativeType::TextSized(max_len as u32)
            } else {
                NativeType::BpcharSized(max_len as u32)
            }
        }
        _ => {
            return Err(HostError::new(
                s.line,
                "unsupported PostgreSQL type modifier",
            ));
        }
    };
    s.skip_hspace();
    s.expect_byte(b')')?;
    Ok(sized)
}

fn parse_native_type(
    s: &mut Scanner<'_>,
    engine: Option<DbEngine>,
) -> Result<NativeType, HostError> {
    let ty = s.read_ident()?;
    let nt = match ty {
        "bigint" => NativeType::Bigint,
        "integer" => NativeType::Integer,
        "smallint" => NativeType::Smallint,
        "numeric" => NativeType::Numeric,
        "double" => NativeType::Double,
        "real" => NativeType::Real,
        "boolean" => NativeType::Boolean,
        "text" => NativeType::Text,
        "bpchar" => NativeType::Bpchar,
        "uuid" => NativeType::Uuid,
        "blob" => NativeType::Blob,
        "bytea" => NativeType::Bytea,
        "date" => NativeType::Date,
        "timestamptz" => NativeType::Timestamptz,
        "timestamp" => NativeType::Timestamp,
        "duration_us" => NativeType::DurationUs,
        _ => {
            return Err(HostError::new(
                s.line,
                format!("unknown native lock type '{ty}'"),
            ));
        }
    };
    check_engine_native_type(s.line, engine, nt)?;
    if engine == Some(DbEngine::Postgres) && s.eat_byte(b'(') {
        return parse_pg_type_modifier_args(s, nt);
    }
    Ok(nt)
}

fn read_pg_type_modifier(s: &mut Scanner<'_>) -> Result<i16, HostError> {
    s.skip_hspace();
    let neg = s.eat_byte(b'-');
    let start = s.pos;
    while s.peek_byte().is_some_and(|b| b.is_ascii_digit()) {
        s.pos += 1;
    }
    let digits = &s.src[start..s.pos];
    if digits.is_empty() || (digits.len() > 1 && digits.starts_with('0')) || (neg && digits == "0")
    {
        return Err(HostError::new(
            s.line,
            "expected canonical PostgreSQL type modifier integer",
        ));
    }
    let raw = if neg {
        &s.src[start - 1..s.pos]
    } else {
        digits
    };
    raw.parse()
        .map_err(|_| HostError::new(s.line, "expected PostgreSQL type modifier integer"))
}

struct ColAttrFlags {
    trust_override: Option<Trust>,
    person_id: bool,
    non_additive: bool,
}

fn apply_col_host_attr(
    line: usize,
    item: &str,
    nullable: bool,
    flags: &mut ColAttrFlags,
) -> Result<(), HostError> {
    match item {
        "trusted" => {
            if flags.trust_override == Some(Trust::Untrusted) {
                return Err(HostError::new(
                    line,
                    "conflicting trusted and untrusted attributes",
                ));
            }
            flags.trust_override = Some(Trust::Trusted);
        }
        "untrusted" => {
            if flags.trust_override == Some(Trust::Trusted) {
                return Err(HostError::new(
                    line,
                    "conflicting trusted and untrusted attributes",
                ));
            }
            flags.trust_override = Some(Trust::Untrusted);
        }
        "person_id" => {
            if nullable {
                return Err(HostError::new(
                    line,
                    "person_id cannot be placed on nullable column",
                ));
            }
            flags.person_id = true;
        }
        "non_additive" => flags.non_additive = true,
        _ => (),
    }
    Ok(())
}

fn parse_col_attrs(
    s: &mut Scanner<'_>,
    name: String,
    native_type: NativeType,
    nullable: bool,
) -> Result<ColLock, HostError> {
    let base = native_type.base();
    s.expect_byte(b'[')?;
    s.skip_ws();
    let mut tags: Vec<String> = Vec::new();
    let mut attrs: Vec<String> = Vec::new();
    let mut flags = ColAttrFlags {
        trust_override: None,
        person_id: false,
        non_additive: false,
    };

    if !s.eat_byte(b']') {
        loop {
            s.skip_ws();
            let item = s.read_ident()?.to_owned();
            if is_host_attr(&item) {
                if let Some(prev) = attrs.last()
                    && quote(prev) >= quote(&item)
                {
                    return Err(HostError::new(
                        s.line,
                        "host attributes must be sorted without duplicates",
                    ));
                }
                apply_col_host_attr(s.line, &item, nullable, &mut flags)?;
                attrs.push(item);
            } else {
                if !attrs.is_empty() {
                    return Err(HostError::new(
                        s.line,
                        "confidentiality tags must precede host attributes in lock",
                    ));
                }
                if let Some(prev) = tags.last()
                    && quote(prev) >= quote(&item)
                {
                    return Err(HostError::new(
                        s.line,
                        "lock labels must be sorted without duplicates",
                    ));
                }
                tags.push(item);
            }
            s.skip_ws();
            if s.eat_byte(b',') {
                continue;
            }
            if s.eat_byte(b']') {
                break;
            }
            return Err(HostError::new(
                s.line,
                "expected ',' or ']' in attribute list",
            ));
        }
    }

    Ok(ColLock {
        name,
        native_type,
        base,
        nullable,
        tags,
        trust_override: flags.trust_override,
        person_id: flags.person_id,
        non_additive: flags.non_additive,
    })
}

fn parse_key_tuple(s: &mut Scanner<'_>, columns: &[ColLock]) -> Result<Vec<String>, HostError> {
    s.expect_byte(b'(')?;
    s.skip_ws();
    let mut key: Vec<String> = Vec::new();
    loop {
        s.skip_ws();
        s.expect_byte(b'.')?;
        let name = if s.peek_byte() == Some(b'"') {
            s.read_string()?
        } else {
            s.read_ident()?.to_owned()
        };
        let Some(col) = columns.iter().find(|c| c.name == name) else {
            return Err(HostError::new(
                s.line,
                format!("key references unknown column '.{name}'"),
            ));
        };
        if col.nullable {
            return Err(HostError::new(
                s.line,
                format!("key column '.{name}' must be non-nullable"),
            ));
        }
        if let Some(prev) = key.last()
            && quote(prev) >= quote(&name)
        {
            return Err(HostError::new(
                s.line,
                "key columns must be sorted without duplicates",
            ));
        }
        key.push(name);
        s.skip_ws();
        if s.eat_byte(b',') {
            continue;
        }
        if s.eat_byte(b')') {
            return Ok(key);
        }
        return Err(HostError::new(s.line, "expected ',' or ')' in key tuple"));
    }
}
