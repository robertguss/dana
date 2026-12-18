#![forbid(unsafe_code)]
use super::{
    HostError, Scanner, has_no_controls, is_supported_file_pattern, match_single_segment_pattern,
    validate_source_utf8,
};
use crate::ir::{Base, Trust, Wire, quote};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DbEngine {
    Postgres,
    Sqlite,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NativeType {
    Bigint,
    Integer,
    Smallint,
    Numeric,
    NumericSized { precision: u16, scale: i16 },
    Double,
    Real,
    Boolean,
    Text,
    TextSized(u32),
    Bpchar,
    BpcharSized(u32),
    Uuid,
    Blob,
    Bytea,
    Date,
    Timestamptz,
    TimestamptzSized(u8),
    Timestamp,
    TimestampSized(u8),
    DurationUs,
}

impl NativeType {
    pub fn base(self) -> Base {
        match self {
            Self::Bigint | Self::Integer | Self::Smallint => Base::Int,
            Self::Numeric | Self::NumericSized { .. } => Base::Decimal,
            Self::Double | Self::Real => Base::Float,
            Self::Boolean => Base::Bool,
            Self::Text | Self::TextSized(_) | Self::Bpchar | Self::BpcharSized(_) | Self::Uuid => {
                Base::Text
            }
            Self::Blob | Self::Bytea => Base::Bytes,
            Self::Date => Base::Date,
            Self::Timestamptz
            | Self::TimestamptzSized(_)
            | Self::Timestamp
            | Self::TimestampSized(_) => Base::Timestamp,
            Self::DurationUs => Base::Duration,
        }
    }

    #[must_use]
    pub fn narrows_postgres_write(self) -> bool {
        match self {
            Self::Integer
            | Self::Smallint
            | Self::Real
            | Self::TextSized(_)
            | Self::Bpchar
            | Self::BpcharSized(_)
            | Self::Uuid => true,
            Self::TimestamptzSized(precision) | Self::TimestampSized(precision) => precision < 6,
            Self::NumericSized { precision, scale } => {
                scale < 18 || i32::from(precision) - i32::from(scale) < 21
            }
            Self::Bigint
            | Self::Numeric
            | Self::Double
            | Self::Boolean
            | Self::Text
            | Self::Blob
            | Self::Bytea
            | Self::Date
            | Self::Timestamptz
            | Self::Timestamp
            | Self::DurationUs => false,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColLock {
    pub name: String,
    pub native_type: NativeType,
    pub base: Base,
    pub nullable: bool,
    pub tags: Vec<String>,
    pub trust_override: Option<Trust>,
    pub person_id: bool,
    pub non_additive: bool,
}

impl ColLock {
    pub fn effective_trust(&self) -> Trust {
        match self.trust_override {
            Some(t) => t,
            None if matches!(self.base, Base::Text | Base::Bytes) => Trust::Untrusted,
            None => Trust::Trusted,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntryLock {
    pub row: Vec<String>,
    pub row_trust: Trust,
    pub order: Vec<String>,
    pub order_trust: Trust,
    pub columns: Vec<ColLock>,
    pub keys: Vec<Vec<String>>,
}

impl EntryLock {
    pub fn col(&self, raw: &str) -> Option<&ColLock> {
        self.columns.iter().find(|c| c.name == raw)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DbSection {
    pub engine: DbEngine,
    pub tables: BTreeMap<String, EntryLock>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SchemaLock {
    pub databases: BTreeMap<String, DbSection>,
    pub files: BTreeMap<String, EntryLock>,
}

impl SchemaLock {
    pub fn lookup_db(&self, conn: &str, table: &str) -> Option<&EntryLock> {
        self.databases.get(conn).and_then(|d| d.tables.get(table))
    }

    pub fn lookup_file(&self, path: &str) -> Option<&EntryLock> {
        self.lookup_file_checked(path).ok().flatten()
    }

    pub fn lookup_file_checked(&self, path: &str) -> Result<Option<&EntryLock>, String> {
        if let Some(exact) = self.files.get(path) {
            return Ok(Some(exact));
        }
        let mut matched: Vec<(&str, &EntryLock)> = Vec::new();
        for (pat, entry) in &self.files {
            if pat.contains('*') && match_single_segment_pattern(pat, path) {
                matched.push((pat.as_str(), entry));
            }
        }
        match matched.len() {
            0 => Ok(None),
            1 => Ok(Some(matched[0].1)),
            _ => Err(format!(
                "ambiguous wildcard schema.lock match for file \"{path}\""
            )),
        }
    }
}

pub fn parse_lock(bytes: &[u8]) -> Result<SchemaLock, HostError> {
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
        let kw = s.read_ident()?;
        match kw {
            "database" => {
                if section_stage > 0 {
                    return Err(HostError::new(
                        s.line,
                        "database sections must precede file entries",
                    ));
                }
                need_space(&mut s)?;
                let db_name = s.read_ident()?.to_owned();
                if let Some(prev) = &prev_db
                    && quote(prev) >= quote(&db_name)
                {
                    return Err(HostError::new(
                        s.line,
                        "database sections must be strictly sorted by name",
                    ));
                }
                prev_db = Some(db_name.clone());
                need_space(&mut s)?;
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
                    need_space(&mut s)?;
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
                    let entry = parse_entry_block(&mut s, Some(engine))?;
                    tables.insert(tbl_name, entry);
                }
                if tables.is_empty() {
                    return Err(HostError::new(
                        s.line,
                        "database section must contain at least one table",
                    ));
                }
                lock.databases.insert(db_name, DbSection { engine, tables });
            }
            "file" => {
                section_stage = 1;
                need_space(&mut s)?;
                let path = s.read_string()?;
                if !is_supported_file_pattern(&path) {
                    return Err(HostError::new(
                        s.line,
                        "invalid or unsupported relative file path in lock",
                    ));
                }
                if let Some(prev) = &prev_file
                    && quote(prev) >= quote(&path)
                {
                    return Err(HostError::new(
                        s.line,
                        "file entries must be strictly sorted by path",
                    ));
                }
                prev_file = Some(path.clone());
                let entry = parse_entry_block(&mut s, None)?;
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
        let col_name = if s.peek_byte() == Some(b'"') {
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
            raw
        } else {
            let ident = s.read_ident()?;
            if ident == "key" && {
                let mut look = Scanner::new(s.rest(), s.line);
                look.skip_ws();
                look.peek_byte() == Some(b'(')
            } {
                in_keys = true;
                s.skip_ws();
                let key = parse_key_tuple(s, &columns)?;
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
                continue;
            }
            if in_keys {
                return Err(HostError::new(
                    s.line,
                    "column declarations cannot follow key tuples",
                ));
            }
            ident.to_owned()
        };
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
        let col = parse_col_attrs(s, col_name, native_type, nullable)?;
        columns.push(col);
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
    match (engine, nt) {
        (Some(DbEngine::Postgres), NativeType::Blob) => {
            return Err(HostError::new(
                s.line,
                "native type 'blob' is not valid in postgres lock entry (use 'bytea')",
            ));
        }
        (Some(DbEngine::Sqlite), NativeType::Bytea) => {
            return Err(HostError::new(
                s.line,
                "native type 'bytea' is not valid in sqlite lock entry (use 'blob')",
            ));
        }
        (Some(DbEngine::Sqlite) | None, NativeType::Smallint) => {
            return Err(HostError::new(
                s.line,
                "native type 'smallint' is only valid in postgres lock entries",
            ));
        }
        (Some(DbEngine::Sqlite) | None, NativeType::Uuid) => {
            return Err(HostError::new(
                s.line,
                "native type 'uuid' is only valid in postgres lock entries",
            ));
        }
        (Some(DbEngine::Sqlite) | None, NativeType::Bpchar) => {
            return Err(HostError::new(
                s.line,
                "native type 'bpchar' is only valid in postgres lock entries",
            ));
        }
        (Some(DbEngine::Sqlite) | None, NativeType::Timestamp) => {
            return Err(HostError::new(
                s.line,
                "native type 'timestamp' is only valid in postgres lock entries",
            ));
        }
        _ => {}
    }
    if engine == Some(DbEngine::Postgres) && s.eat_byte(b'(') {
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
            NativeType::Timestamptz => {
                let precision = read_pg_type_modifier(s)?;
                if !(0..=6).contains(&precision) {
                    return Err(HostError::new(
                        s.line,
                        "PostgreSQL timestamp precision out of range",
                    ));
                }
                NativeType::TimestamptzSized(precision as u8)
            }
            NativeType::Timestamp => {
                let precision = read_pg_type_modifier(s)?;
                if !(0..=6).contains(&precision) {
                    return Err(HostError::new(
                        s.line,
                        "PostgreSQL timestamp precision out of range",
                    ));
                }
                NativeType::TimestampSized(precision as u8)
            }
            NativeType::Text => {
                s.skip_hspace();
                let max_len = s.read_pos_usize()?;
                if max_len > 10_485_760 {
                    return Err(HostError::new(
                        s.line,
                        "PostgreSQL text length modifier out of range",
                    ));
                }
                NativeType::TextSized(max_len as u32)
            }
            NativeType::Bpchar => {
                s.skip_hspace();
                let max_len = s.read_pos_usize()?;
                if max_len > 10_485_760 {
                    return Err(HostError::new(
                        s.line,
                        "PostgreSQL bpchar length modifier out of range",
                    ));
                }
                NativeType::BpcharSized(max_len as u32)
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
        return Ok(sized);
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
    let mut trust_override = None;
    let mut person_id = false;
    let mut non_additive = false;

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
                match item.as_str() {
                    "trusted" => {
                        if trust_override == Some(Trust::Untrusted) {
                            return Err(HostError::new(
                                s.line,
                                "conflicting trusted and untrusted attributes",
                            ));
                        }
                        trust_override = Some(Trust::Trusted);
                    }
                    "untrusted" => {
                        if trust_override == Some(Trust::Trusted) {
                            return Err(HostError::new(
                                s.line,
                                "conflicting trusted and untrusted attributes",
                            ));
                        }
                        trust_override = Some(Trust::Untrusted);
                    }
                    "person_id" => {
                        if nullable {
                            return Err(HostError::new(
                                s.line,
                                "person_id cannot be placed on nullable column",
                            ));
                        }
                        person_id = true;
                    }
                    "non_additive" => non_additive = true,
                    _ => (),
                }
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
        trust_override,
        person_id,
        non_additive,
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
