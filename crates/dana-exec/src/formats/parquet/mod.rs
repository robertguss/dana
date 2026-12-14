#![forbid(unsafe_code)]

mod cursor;
pub mod decode;
pub mod delta;
pub mod reader;
pub mod rle;
pub mod snappy;
pub mod stats;
pub mod thrift;
mod thrift_meta;
mod thrift_read;
mod thrift_write;
pub mod writer;

use thrift::CompressionCodec;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParquetCompression {
    Uncompressed,
    Gzip,
    Zstd,
}

impl ParquetCompression {
    #[must_use]
    pub const fn to_codec(self) -> CompressionCodec {
        match self {
            Self::Uncompressed => CompressionCodec::Uncompressed,
            Self::Gzip => CompressionCodec::Gzip,
            Self::Zstd => CompressionCodec::Zstd,
        }
    }

    pub fn from_codec(codec: CompressionCodec) -> Result<Self, String> {
        match codec {
            CompressionCodec::Uncompressed => Ok(Self::Uncompressed),
            CompressionCodec::Gzip => Ok(Self::Gzip),
            CompressionCodec::Zstd => Ok(Self::Zstd),
            other => Err(format!(
                "unsupported Parquet compression codec {other:?} (only UNCOMPRESSED, GZIP, ZSTD are supported)"
            )),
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
