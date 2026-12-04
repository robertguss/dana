//! Built-in native data formats, transparent compression, crypto, calendar/TZif temporal math,
//! streaming CSV/TSV & JSON/JSONL quarantine codecs, PKZIP, OOXML Excel (`.xlsx`), Apache Parquet,
//! schema inference, and synthetic data generation.

pub mod arrow_ipc;
pub mod compress;
pub mod constraint;
pub mod crypto;
pub mod csv;
pub mod fake;
pub mod glob;
pub mod infer;
pub mod json;
pub mod parquet;
pub mod pii_scan;
pub mod quarantine;
pub mod regex;
pub mod time;
pub mod twin;
pub mod xlsx;
pub mod zip;

#[derive(Clone, Copy, Debug)]
pub(crate) struct InputSchema<'a> {
    pub table: &'a crate::core::syntax::TableTy,
    pub source_names: &'a [Option<String>],
}

impl<'a> From<&'a crate::core::syntax::TableTy> for InputSchema<'a> {
    fn from(table: &'a crate::core::syntax::TableTy) -> Self {
        Self {
            table,
            source_names: &[],
        }
    }
}

impl<'a> InputSchema<'a> {
    pub fn alias(self, index: usize) -> Option<&'a str> {
        self.source_names.get(index).and_then(Option::as_deref)
    }

    pub fn has_alias(self, name: &str) -> bool {
        self.source_names
            .iter()
            .flatten()
            .any(|alias| alias == name)
    }

    pub fn source_name(self, index: usize) -> &'a str {
        self.alias(index).unwrap_or(&self.table.cols[index].name)
    }
}
