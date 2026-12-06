#![forbid(unsafe_code)]
use super::{
    HostError, Scanner, is_valid_https_host, is_valid_https_path, is_valid_rel_path,
    validate_source_utf8,
};
use crate::ir::{Base, Trust, Wire, quote};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DbEngine {
    Postgres,
    Sqlite,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColLock {
    pub name: String,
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
    pub order: Vec<String>,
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
    pub https: BTreeMap<(String, String), EntryLock>,
}

impl SchemaLock {
    pub fn lookup_db(&self, conn: &str, table: &str) -> Option<&EntryLock> {
        self.databases.get(conn).and_then(|d| d.tables.get(table))
    }

    pub fn lookup_file(&self, path: &str) -> Option<&EntryLock> {
        self.files.get(path)
    }

    pub fn lookup_https(&self, host: &str, path: &str) -> Option<&EntryLock> {
        self.https.get(&(host.to_owned(), path.to_owned()))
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
    let mut prev_https: Option<(String, String)> = None;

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
                        "database sections must precede file and https entries",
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
                    if tbl_name.is_empty() {
                        return Err(HostError::new(s.line, "table name cannot be empty"));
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
                    let entry = parse_entry_block(&mut s)?;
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
                if section_stage > 1 {
                    return Err(HostError::new(
                        s.line,
                        "file entries must precede https entries",
                    ));
                }
                section_stage = 1;
                need_space(&mut s)?;
                let path = s.read_string()?;
                if !is_valid_rel_path(&path) {
                    return Err(HostError::new(s.line, "invalid relative file path in lock"));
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
                let entry = parse_entry_block(&mut s)?;
                lock.files.insert(path, entry);
            }
            "https" => {
                section_stage = 2;
                need_space(&mut s)?;
                let host = s.read_string()?;
                if !is_valid_https_host(&host) {
                    return Err(HostError::new(s.line, "invalid https host in lock"));
                }
                need_space(&mut s)?;
                let path = s.read_string()?;
                if !is_valid_https_path(&path) {
                    return Err(HostError::new(s.line, "invalid https path in lock"));
                }
                if let Some((ph, pp)) = &prev_https
                    && (quote(ph), quote(pp)) >= (quote(&host), quote(&path))
                {
                    return Err(HostError::new(
                        s.line,
                        "https entries must be strictly sorted by host and path",
                    ));
                }
                prev_https = Some((host.clone(), path.clone()));
                let entry = parse_entry_block(&mut s)?;
                lock.https.insert((host, path), entry);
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

fn parse_entry_block(s: &mut Scanner<'_>) -> Result<EntryLock, HostError> {
    s.skip_ws();
    s.expect_byte(b'{')?;
    s.skip_ws();
    if s.read_ident()? != "row" {
        return Err(HostError::new(s.line, "expected 'row' floor in lock entry"));
    }
    s.skip_ws();
    let row = parse_sorted_tag_list(s)?;

    s.skip_ws();
    if s.read_ident()? != "order" {
        return Err(HostError::new(
            s.line,
            "expected 'order' floor in lock entry",
        ));
    }
    s.skip_ws();
    let order = parse_sorted_tag_list(s)?;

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
        let col_name = ident.to_owned();
        if !seen_cols.insert(col_name.clone()) {
            return Err(HostError::new(
                s.line,
                format!("duplicate column '{col_name}' in lock entry"),
            ));
        }
        s.skip_ws();
        s.expect_byte(b':')?;
        s.skip_ws();
        let base = parse_native_type(s)?;
        s.skip_hspace();
        let nullable = s.eat_byte(b'?');
        s.skip_ws();
        let col = parse_col_attrs(s, col_name, base, nullable)?;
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
        order,
        columns,
        keys,
    })
}

fn is_host_attr(s: &str) -> bool {
    matches!(s, "trusted" | "untrusted" | "person_id" | "non_additive")
}

fn parse_sorted_tag_list(s: &mut Scanner<'_>) -> Result<Vec<String>, HostError> {
    s.expect_byte(b'[')?;
    s.skip_ws();
    let mut tags = Vec::new();
    if s.eat_byte(b']') {
        return Ok(tags);
    }
    loop {
        s.skip_ws();
        let tag = s.read_ident()?.to_owned();
        if is_host_attr(&tag) {
            return Err(HostError::new(
                s.line,
                format!("host attribute '{tag}' is not valid in row/order floor"),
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
        s.skip_ws();
        if s.eat_byte(b',') {
            continue;
        }
        if s.eat_byte(b']') {
            return Ok(tags);
        }
        return Err(HostError::new(s.line, "expected ',' or ']' in tag list"));
    }
}

fn parse_native_type(s: &mut Scanner<'_>) -> Result<Base, HostError> {
    let ty = s.read_ident()?;
    match ty {
        "bigint" | "integer" => Ok(Base::Int),
        "numeric" => Ok(Base::Decimal),
        "double" | "real" => Ok(Base::Float),
        "boolean" => Ok(Base::Bool),
        "text" => Ok(Base::Text),
        "blob" | "bytea" => Ok(Base::Bytes),
        "date" => Ok(Base::Date),
        "timestamptz" => Ok(Base::Timestamp),
        "duration_us" => Ok(Base::Duration),
        _ => Err(HostError::new(
            s.line,
            format!("unknown native lock type '{ty}'"),
        )),
    }
}

fn parse_col_attrs(
    s: &mut Scanner<'_>,
    name: String,
    base: Base,
    nullable: bool,
) -> Result<ColLock, HostError> {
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
        let name = s.read_ident()?.to_owned();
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
