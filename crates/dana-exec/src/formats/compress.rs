#![forbid(unsafe_code)]

use crate::ffi::{GzipReader, GzipWriter, ZstdReader, ZstdWriter};
use std::fmt;
use std::io::{self, BufReader, Read, Write};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CompressionKind {
    Plain,
    Gzip,
    Zstd,
}

enum DecodeInner<R: Read> {
    Plain(R),
    Gzip(GzipReader<R>),
    Zstd(ZstdReader<R>),
}

pub struct StreamDecoder<R: Read> {
    kind: CompressionKind,
    inner: DecodeInner<R>,
}

impl<R: Read> fmt::Debug for StreamDecoder<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StreamDecoder")
            .field("kind", &self.kind)
            .finish_non_exhaustive()
    }
}

impl<R: Read> StreamDecoder<R> {
    pub fn with_kind(reader: R, kind: CompressionKind) -> io::Result<Self> {
        let inner = match kind {
            CompressionKind::Plain => DecodeInner::Plain(reader),
            CompressionKind::Gzip => DecodeInner::Gzip(GzipReader::new(reader)?),
            CompressionKind::Zstd => DecodeInner::Zstd(ZstdReader::new(reader)?),
        };
        Ok(Self { kind, inner })
    }

    pub fn into_buf_reader(self) -> BufReader<Self> {
        BufReader::with_capacity(64 * 1024, self)
    }

    #[must_use]
    pub const fn kind(&self) -> CompressionKind {
        self.kind
    }
}

impl<R: Read> Read for StreamDecoder<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        match &mut self.inner {
            DecodeInner::Plain(r) => r.read(buf),
            DecodeInner::Gzip(r) => r.read(buf),
            DecodeInner::Zstd(r) => r.read(buf),
        }
    }
}

pub enum StreamEncoder<W: Write> {
    Plain(W),
    Gzip(GzipWriter<W>),
    Zstd(ZstdWriter<W>),
}

impl<W: Write> fmt::Debug for StreamEncoder<W> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Plain(_) => f.write_str("StreamEncoder::Plain"),
            Self::Gzip(_) => f.write_str("StreamEncoder::Gzip"),
            Self::Zstd(_) => f.write_str("StreamEncoder::Zstd"),
        }
    }
}

impl<W: Write> StreamEncoder<W> {
    pub fn new(writer: W, kind: CompressionKind) -> io::Result<Self> {
        match kind {
            CompressionKind::Plain => Ok(Self::Plain(writer)),
            CompressionKind::Gzip => Ok(Self::Gzip(GzipWriter::new(writer)?)),
            CompressionKind::Zstd => Ok(Self::Zstd(ZstdWriter::new(writer)?)),
        }
    }

    pub fn finish(self) -> io::Result<W> {
        match self {
            Self::Plain(mut w) => {
                w.flush()?;
                Ok(w)
            }
            Self::Gzip(w) => w.finish(),
            Self::Zstd(w) => w.finish(),
        }
    }
}

impl<W: Write> Write for StreamEncoder<W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        match self {
            Self::Plain(w) => w.write(buf),
            Self::Gzip(w) => w.write(buf),
            Self::Zstd(w) => w.write(buf),
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        match self {
            Self::Plain(w) => w.flush(),
            Self::Gzip(w) => w.flush(),
            Self::Zstd(w) => w.flush(),
        }
    }
}
