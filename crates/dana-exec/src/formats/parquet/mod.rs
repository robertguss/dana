#![forbid(unsafe_code)]

mod decode;
pub mod reader;
pub mod writer;

use parquet::basic::{Compression, GzipLevel, ZstdLevel};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParquetCompression {
    Uncompressed,
    Gzip,
    Zstd,
}

impl ParquetCompression {
    #[must_use]
    pub fn to_parquet_compression(self) -> Compression {
        match self {
            Self::Uncompressed => Compression::UNCOMPRESSED,
            Self::Gzip => Compression::GZIP(GzipLevel::default()),
            Self::Zstd => Compression::ZSTD(ZstdLevel::default()),
        }
    }

    pub fn parse_cli(s: &str) -> Result<Self, String> {
        match s.to_ascii_lowercase().as_str() {
            "uncompressed" | "none" => Ok(Self::Uncompressed),
            "gzip" => Ok(Self::Gzip),
            "zstd" => Ok(Self::Zstd),
            _ => Err(format!(
                "invalid --parquet-compression '{}': expected uncompressed, gzip, or zstd",
                dana_core::firewall::FirewallRules::<Vec<u8>>::default().scrub_error(s)
            )),
        }
    }
}
