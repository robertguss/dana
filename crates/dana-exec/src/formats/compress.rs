#![forbid(unsafe_code)]

use flate2::Compression;
use flate2::read::MultiGzDecoder;
use flate2::write::GzEncoder;
use std::fmt;
use std::io::{self, BufReader, Read, Write};
use zstd::stream::read::Decoder as ZstdDecoder;
use zstd::stream::write::Encoder as ZstdEncoder;

const DEFAULT_GZIP_LEVEL: u32 = 6;
const DEFAULT_ZSTD_LEVEL: i32 = 3;
const BLOCK_CHUNK_SIZE: usize = 32 * 1024;

struct TrackingReader<R> {
    inner: R,
    any_bytes_seen: bool,
}

impl<R: Read> Read for TrackingReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.inner.read(buf)?;
        if n > 0 {
            self.any_bytes_seen = true;
        }
        Ok(n)
    }
}

pub struct GzipReader<R: Read> {
    inner: MultiGzDecoder<TrackingReader<R>>,
    eof: bool,
}

impl<R: Read> fmt::Debug for GzipReader<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GzipReader")
            .field("eof", &self.eof)
            .finish_non_exhaustive()
    }
}

impl<R: Read> GzipReader<R> {
    pub fn new(inner: R) -> io::Result<Self> {
        Ok(Self {
            inner: MultiGzDecoder::new(TrackingReader {
                inner,
                any_bytes_seen: false,
            }),
            eof: false,
        })
    }
}

impl<R: Read> Read for GzipReader<R> {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        if out.is_empty() || self.eof {
            return Ok(0);
        }
        let n = self.inner.read(out)?;
        if n == 0 {
            if !self.inner.get_ref().any_bytes_seen {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "empty gzip stream",
                ));
            }
            self.eof = true;
        }
        Ok(n)
    }
}

pub struct GzipWriter<W: Write> {
    inner: Option<GzEncoder<W>>,
}

impl<W: Write> fmt::Debug for GzipWriter<W> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GzipWriter")
            .field("finished", &self.inner.is_none())
            .finish_non_exhaustive()
    }
}

impl<W: Write> GzipWriter<W> {
    pub fn new(inner: W) -> io::Result<Self> {
        Self::with_level(inner, DEFAULT_GZIP_LEVEL as i32)
    }

    pub fn with_level(inner: W, level: i32) -> io::Result<Self> {
        let clamped = level.clamp(0, 9) as u32;
        Ok(Self {
            inner: Some(GzEncoder::new(inner, Compression::new(clamped))),
        })
    }

    pub fn finish(mut self) -> io::Result<W> {
        let Some(encoder) = self.inner.take() else {
            return Err(io::Error::other("gzip writer already finished"));
        };
        let mut w = encoder.finish()?;
        w.flush()?;
        Ok(w)
    }
}

impl<W: Write> Write for GzipWriter<W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let Some(encoder) = self.inner.as_mut() else {
            return Err(io::Error::other("write after gzip finish"));
        };
        encoder.write(buf)
    }

    fn flush(&mut self) -> io::Result<()> {
        if let Some(encoder) = self.inner.as_mut() {
            encoder.flush()?;
        }
        Ok(())
    }
}

impl<W: Write> Drop for GzipWriter<W> {
    fn drop(&mut self) {
        if let Some(encoder) = self.inner.take() {
            let _ = encoder.finish();
        }
    }
}

pub struct ZstdReader<R: Read> {
    inner: ZstdDecoder<'static, BufReader<TrackingReader<R>>>,
    eof: bool,
}

impl<R: Read> fmt::Debug for ZstdReader<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ZstdReader")
            .field("eof", &self.eof)
            .finish_non_exhaustive()
    }
}

impl<R: Read> ZstdReader<R> {
    pub fn new(inner: R) -> io::Result<Self> {
        let decoder = ZstdDecoder::new(TrackingReader {
            inner,
            any_bytes_seen: false,
        })?;
        Ok(Self {
            inner: decoder,
            eof: false,
        })
    }
}

impl<R: Read> Read for ZstdReader<R> {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        if out.is_empty() || self.eof {
            return Ok(0);
        }
        let n = self.inner.read(out)?;
        if n == 0 {
            if !self.inner.get_ref().get_ref().any_bytes_seen {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "empty zstd stream",
                ));
            }
            self.eof = true;
        }
        Ok(n)
    }
}

pub struct ZstdWriter<W: Write> {
    inner: Option<ZstdEncoder<'static, W>>,
}

impl<W: Write> fmt::Debug for ZstdWriter<W> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ZstdWriter")
            .field("finished", &self.inner.is_none())
            .finish_non_exhaustive()
    }
}

impl<W: Write> ZstdWriter<W> {
    pub fn new(inner: W) -> io::Result<Self> {
        Self::with_level(inner, DEFAULT_ZSTD_LEVEL)
    }

    pub fn with_level(inner: W, level: i32) -> io::Result<Self> {
        let mut encoder = ZstdEncoder::new(inner, level)?;
        encoder.include_checksum(true)?;
        Ok(Self {
            inner: Some(encoder),
        })
    }

    pub fn finish(mut self) -> io::Result<W> {
        let Some(encoder) = self.inner.take() else {
            return Err(io::Error::other("zstd writer already finished"));
        };
        let mut w = encoder.finish()?;
        w.flush()?;
        Ok(w)
    }
}

impl<W: Write> Write for ZstdWriter<W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let Some(encoder) = self.inner.as_mut() else {
            return Err(io::Error::other("write after zstd finish"));
        };
        encoder.write(buf)
    }

    fn flush(&mut self) -> io::Result<()> {
        if let Some(encoder) = self.inner.as_mut() {
            encoder.flush()?;
        }
        Ok(())
    }
}

impl<W: Write> Drop for ZstdWriter<W> {
    fn drop(&mut self) {
        if let Some(encoder) = self.inner.take() {
            let _ = encoder.finish();
        }
    }
}

pub fn gzip_compress_block(input: &[u8], level: i32) -> io::Result<Vec<u8>> {
    let mut writer = GzipWriter::with_level(Vec::new(), level)?;
    writer.write_all(input)?;
    writer.finish()
}

pub fn gzip_decompress_block(input: &[u8], max_output_bytes: usize) -> io::Result<Vec<u8>> {
    if input.is_empty() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "empty gzip block",
        ));
    }
    let mut reader = GzipReader::new(io::Cursor::new(input))?;
    let mut out = Vec::new();
    let mut chunk = [0u8; BLOCK_CHUNK_SIZE];
    loop {
        let n = reader.read(&mut chunk)?;
        if n == 0 {
            break;
        }
        if out.len().saturating_add(n) > max_output_bytes {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("gzip output exceeds limit of {max_output_bytes} bytes"),
            ));
        }
        out.extend_from_slice(&chunk[..n]);
    }
    Ok(out)
}

pub fn zstd_compress_block(input: &[u8], level: i32) -> io::Result<Vec<u8>> {
    let mut writer = ZstdWriter::with_level(Vec::new(), level)?;
    writer.write_all(input)?;
    writer.finish()
}

pub fn zstd_decompress_block(
    input: &[u8],
    expected_size: usize,
    max_output_bytes: usize,
) -> io::Result<Vec<u8>> {
    if input.is_empty() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "empty zstd block",
        ));
    }
    if expected_size > max_output_bytes {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("zstd expected size exceeds limit of {max_output_bytes} bytes"),
        ));
    }
    let mut reader = ZstdReader::new(io::Cursor::new(input))?;
    let mut out = Vec::new();
    let mut chunk = [0u8; BLOCK_CHUNK_SIZE];
    loop {
        let n = reader.read(&mut chunk)?;
        if n == 0 {
            break;
        }
        if out.len().saturating_add(n) > max_output_bytes {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("zstd output exceeds limit of {max_output_bytes} bytes"),
            ));
        }
        out.extend_from_slice(&chunk[..n]);
    }
    if out.len() != expected_size {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "zstd decompressed size mismatch: expected {expected_size}, got {}",
                out.len()
            ),
        ));
    }
    Ok(out)
}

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
