#![forbid(unsafe_code)]
use super::{HostError, match_single_segment_pattern};
use crate::ir::{Base, Trust};
use std::collections::BTreeMap;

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
    super::lock_parse::parse_lock(bytes)
}
