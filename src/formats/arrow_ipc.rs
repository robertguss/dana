#![forbid(unsafe_code)]

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::io::{Cursor, Read, Seek, SeekFrom, Write};

use crate::core::bigint::BigInt;
use crate::core::syntax::{AggKind, ColSpec, Float64, ScalarTy, TableTy, TagSet};
use crate::ffi::{ZstdReader, zstd_compress_block, zstd_decompress_block};
use crate::formats::parquet::lz4_block_into;
use crate::oracle::value::Val;
use crate::vm::batch::{BATCH_SIZE, Batch, Column, ColumnData, NullBitmapBuilder};
use crate::vm::ops::VmTable;

const MAGIC: &[u8; 6] = b"ARROW1";
const MAX_METADATA: usize = 32 * 1024 * 1024;
const MAX_BODY: usize = 256 * 1024 * 1024;
const MAX_ROWS: usize = 16 * 1024 * 1024;
const V5: i16 = 4;
const SCHEMA: u8 = 1;
const DICTIONARY: u8 = 2;
const RECORD: u8 = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArrowFraming {
    File,
    Stream,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ArrowCompression {
    #[default]
    Uncompressed,
    Lz4,
    Zstd,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Type {
    Int { bytes: usize, signed: bool },
    Float(usize),
    Bytes { offsets: usize, utf8: bool },
    Bool,
    Decimal { bytes: usize, scale: i32 },
    Date { millis: bool },
    Timestamp(i16),
    Duration(i16),
}

impl Type {
    fn scalar(self) -> ScalarTy {
        match self {
            Self::Int { .. } => ScalarTy::Int,
            Self::Float(_) => ScalarTy::Float,
            Self::Bytes { utf8: true, .. } => ScalarTy::Text,
            Self::Bytes { utf8: false, .. } => ScalarTy::Bytes,
            Self::Bool => ScalarTy::Bool,
            Self::Decimal { .. } => ScalarTy::Decimal,
            Self::Date { .. } => ScalarTy::Date,
            Self::Timestamp(_) => ScalarTy::Timestamp,
            Self::Duration(_) => ScalarTy::Duration,
        }
    }

    fn from_scalar(ty: &ScalarTy) -> Result<Self, String> {
        match ty {
            ScalarTy::Int => Ok(Self::Int {
                bytes: 8,
                signed: true,
            }),
            ScalarTy::Float => Ok(Self::Float(8)),
            ScalarTy::Text => Ok(Self::Bytes {
                offsets: 4,
                utf8: true,
            }),
            ScalarTy::Bytes => Ok(Self::Bytes {
                offsets: 4,
                utf8: false,
            }),
            ScalarTy::Bool => Ok(Self::Bool),
            ScalarTy::Decimal => Ok(Self::Decimal {
                bytes: 16,
                scale: 18,
            }),
            ScalarTy::Date => Ok(Self::Date { millis: false }),
            ScalarTy::Timestamp => Ok(Self::Timestamp(2)),
            ScalarTy::Duration => Ok(Self::Duration(2)),
            other => Err(format!("unsupported Arrow scalar type {other:?}")),
        }
    }
}

#[derive(Clone, Copy)]
struct Dictionary {
    id: i64,
    index: Type,
}

struct Field {
    name: String,
    ty: Type,
    nullable: bool,
    dict: Option<Dictionary>,
}

fn bytes_at(data: &[u8], offset: usize, len: usize) -> Result<&[u8], String> {
    offset
        .checked_add(len)
        .and_then(|end| data.get(offset..end))
        .ok_or_else(|| "truncated Arrow IPC buffer".to_string())
}

fn word<const N: usize>(data: &[u8], offset: usize) -> Result<[u8; N], String> {
    bytes_at(data, offset, N)?
        .try_into()
        .map_err(|_| "invalid Arrow word".to_string())
}

fn u32_at(data: &[u8], offset: usize) -> Result<u32, String> {
    Ok(u32::from_le_bytes(word(data, offset)?))
}

fn i64_at(data: &[u8], offset: usize) -> Result<i64, String> {
    Ok(i64::from_le_bytes(word(data, offset)?))
}

fn size(n: i64, limit: usize) -> Result<usize, String> {
    usize::try_from(n)
        .ok()
        .filter(|&n| n <= limit)
        .ok_or_else(|| "invalid Arrow IPC size or offset".to_string())
}

fn indirect(data: &[u8], offset: usize) -> Result<usize, String> {
    let delta = u32_at(data, offset)? as usize;
    offset
        .checked_add(delta)
        .filter(|&i| delta != 0 && i < data.len())
        .ok_or_else(|| "invalid Arrow FlatBuffer offset".to_string())
}

#[derive(Clone, Copy)]
struct Fb<'a> {
    data: &'a [u8],
    offset: usize,
    fields: &'a [u8],
    object_size: usize,
}

impl<'a> Fb<'a> {
    fn new(data: &'a [u8], offset: usize) -> Result<Self, String> {
        let distance = i32::from_le_bytes(word(data, offset)?);
        let vtable = if distance < 0 {
            offset.checked_add(distance.unsigned_abs() as usize)
        } else {
            offset.checked_sub(distance as usize)
        }
        .ok_or("invalid Arrow FlatBuffer vtable")?;
        let len = u16::from_le_bytes(word(data, vtable)?) as usize;
        let object_size = u16::from_le_bytes(word(data, vtable + 2)?) as usize;
        if len < 4 || !len.is_multiple_of(2) || object_size < 4 {
            return Err("invalid Arrow FlatBuffer vtable layout".to_string());
        }
        bytes_at(data, offset, object_size)?;
        let fields = bytes_at(data, vtable + 4, len - 4)?;
        Ok(Self {
            data,
            offset,
            fields,
            object_size,
        })
    }

    fn root(data: &'a [u8]) -> Result<Self, String> {
        Self::new(data, indirect(data, 0)?)
    }

    fn field(self, index: usize, width: usize) -> Result<Option<usize>, String> {
        let Some(raw) = self.fields.get(index * 2..index * 2 + 2) else {
            return Ok(None);
        };
        let offset = u16::from_le_bytes([raw[0], raw[1]]) as usize;
        if offset == 0 {
            return Ok(None);
        }
        if offset < 4 || offset + width > self.object_size {
            return Err("invalid Arrow FlatBuffer field offset".to_string());
        }
        Ok(Some(self.offset + offset))
    }

    fn scalar<const N: usize>(self, index: usize, default: [u8; N]) -> Result<[u8; N], String> {
        self.field(index, N)?
            .map_or(Ok(default), |pos| word(self.data, pos))
    }

    fn byte(self, index: usize) -> Result<u8, String> {
        Ok(self.scalar(index, [0])?[0])
    }

    fn short(self, index: usize) -> Result<i16, String> {
        Ok(i16::from_le_bytes(self.scalar(index, [0; 2])?))
    }

    fn int(self, index: usize, default: i32) -> Result<i32, String> {
        Ok(i32::from_le_bytes(
            self.scalar(index, default.to_le_bytes())?,
        ))
    }

    fn long(self, index: usize) -> Result<i64, String> {
        Ok(i64::from_le_bytes(self.scalar(index, [0; 8])?))
    }

    fn reference(self, index: usize) -> Result<Option<usize>, String> {
        self.field(index, 4)?
            .map(|p| indirect(self.data, p))
            .transpose()
    }

    fn table(self, index: usize) -> Result<Option<Self>, String> {
        self.reference(index)?
            .map(|p| Self::new(self.data, p))
            .transpose()
    }

    fn required(self, index: usize) -> Result<Self, String> {
        self.table(index)?
            .ok_or_else(|| "missing Arrow FlatBuffer table".to_string())
    }

    fn vector(self, index: usize, width: usize) -> Result<&'a [u8], String> {
        let Some(pos) = self.reference(index)? else {
            return Ok(&[]);
        };
        let length = u32_at(self.data, pos)? as usize;
        let bytes = length
            .checked_mul(width)
            .ok_or("Arrow vector size overflow")?;
        bytes_at(self.data, pos + 4, bytes)
    }

    fn string(self, index: usize) -> Result<String, String> {
        let data = self.vector(index, 1)?;
        String::from_utf8(data.to_vec()).map_err(|_| "invalid UTF-8 in Arrow schema".to_string())
    }
}

fn integer(meta: Fb<'_>) -> Result<Type, String> {
    let bytes = match meta.int(0, 0)? {
        width @ (8 | 16 | 32 | 64) => width as usize / 8,
        _ => return Err("unsupported Arrow integer width".to_string()),
    };
    Ok(Type::Int {
        bytes,
        signed: meta.byte(1)? != 0,
    })
}

fn read_schema(schema: Fb<'_>) -> Result<Vec<Field>, String> {
    if schema.short(0)? != 0 {
        return Err("big-endian Arrow IPC is unsupported".to_string());
    }
    let Some(vector) = schema.reference(1)? else {
        return Ok(Vec::new());
    };
    let bytes = schema.vector(1, 4)?;
    let mut fields = Vec::new();
    let mut names = HashSet::new();
    for offset in (0..bytes.len()).step_by(4) {
        let field = Fb::new(schema.data, indirect(schema.data, vector + 4 + offset)?)?;
        if !field.vector(5, 4)?.is_empty() {
            return Err("nested Arrow IPC fields are unsupported".to_string());
        }
        let meta = field.required(3)?;
        let ty = match field.byte(2)? {
            2 => integer(meta)?,
            3 => Type::Float(match meta.short(0)? {
                1 => 4,
                2 => 8,
                _ => return Err("unsupported Arrow float precision".to_string()),
            }),
            kind @ (4 | 5 | 19 | 20) => Type::Bytes {
                offsets: if kind >= 19 { 8 } else { 4 },
                utf8: matches!(kind, 5 | 20),
            },
            6 => Type::Bool,
            7 => {
                let bytes = match meta.int(2, 128)? {
                    bits @ (32 | 64 | 128 | 256) => bits as usize / 8,
                    _ => return Err("unsupported Arrow decimal width".to_string()),
                };
                let scale = meta.int(1, 0)?;
                if !(-76..=76).contains(&scale) {
                    return Err("unsupported Arrow decimal scale".to_string());
                }
                Type::Decimal { bytes, scale }
            }
            8 => {
                let unit = i16::from_le_bytes(meta.scalar(0, 1i16.to_le_bytes())?);
                if !matches!(unit, 0 | 1) {
                    return Err("invalid Arrow date unit".to_string());
                }
                Type::Date { millis: unit == 1 }
            }
            10 => Type::Timestamp(meta.short(0)?),
            18 => Type::Duration(i16::from_le_bytes(meta.scalar(0, 1i16.to_le_bytes())?)),
            _ => return Err("unsupported Arrow IPC field type".to_string()),
        };
        let dict = if let Some(dict) = field.table(4)? {
            if dict.short(3)? != 0 {
                return Err("unsupported Arrow dictionary kind".to_string());
            }
            Some(Dictionary {
                id: dict.long(0)?,
                index: dict
                    .table(1)?
                    .map(integer)
                    .transpose()?
                    .unwrap_or(Type::Int {
                        bytes: 4,
                        signed: true,
                    }),
            })
        } else {
            None
        };
        let name = field.string(0)?;
        if !names.insert(name.clone()) {
            return Err("duplicate Arrow column name".to_string());
        }
        fields.push(Field {
            name,
            ty,
            nullable: field.byte(1)? != 0,
            dict,
        });
    }
    Ok(fields)
}

fn version(meta: Fb<'_>) -> Result<(), String> {
    if !matches!(meta.short(0)?, 3 | V5) {
        return Err("unsupported Arrow metadata version".to_string());
    }
    Ok(())
}

pub fn read_arrow_bytes(data: &[u8], schema: Option<&TableTy>) -> Result<VmTable, String> {
    read_arrow_bytes_with_input_schema(data, schema.map(Into::into))
}

pub(crate) fn read_arrow_bytes_with_input_schema(
    data: &[u8],
    schema: Option<super::InputSchema<'_>>,
) -> Result<VmTable, String> {
    let mut reader = Cursor::new(data);
    if data.starts_with(MAGIC) {
        read_arrow_file_with_input_schema(&mut reader, schema)
    } else {
        read_arrow_stream_with_input_schema(&mut reader, schema)
    }
}

struct Message {
    metadata: Vec<u8>,
    body: Vec<u8>,
    prefix: usize,
}

fn read_piece(reader: &mut impl Read, len: usize) -> Result<Vec<u8>, String> {
    let mut out = Vec::with_capacity(len.min(64 * 1024));
    reader
        .take(len as u64)
        .read_to_end(&mut out)
        .map_err(|e| e.to_string())?;
    if out.len() != len {
        return Err("truncated Arrow IPC message".to_string());
    }
    Ok(out)
}

fn read_message(reader: &mut impl Read) -> Result<Option<Message>, String> {
    let mut prefix = [0; 4];
    loop {
        match reader.read(&mut prefix[..1]) {
            Ok(0) => return Ok(None),
            Ok(_) => break,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e.to_string()),
        }
    }
    reader
        .read_exact(&mut prefix[1..])
        .map_err(|e| e.to_string())?;
    let mut prefix_size = 4;
    if prefix == [255; 4] {
        reader.read_exact(&mut prefix).map_err(|e| e.to_string())?;
        prefix_size = 8;
    }
    let length = size(i64::from(i32::from_le_bytes(prefix)), MAX_METADATA)?;
    if length == 0 {
        return Ok(None);
    }
    let metadata = read_piece(reader, length)?;
    let header = Fb::root(&metadata)?;
    version(header)?;
    let body = read_piece(reader, size(header.long(3)?, MAX_BODY)?)?;
    Ok(Some(Message {
        metadata,
        body,
        prefix: prefix_size,
    }))
}

pub fn read_arrow_stream(
    reader: &mut impl Read,
    schema: Option<&TableTy>,
) -> Result<VmTable, String> {
    read_arrow_stream_with_input_schema(reader, schema.map(Into::into))
}

pub(crate) fn read_arrow_stream_with_input_schema(
    reader: &mut impl Read,
    schema: Option<super::InputSchema<'_>>,
) -> Result<VmTable, String> {
    let first = read_message(reader)?.ok_or("missing Arrow stream schema")?;
    let header = Fb::root(&first.metadata)?;
    if header.byte(1)? != SCHEMA || !first.body.is_empty() {
        return Err("missing Arrow stream schema".to_string());
    }
    let mut decoder = Decoder::new(read_schema(header.required(2)?)?, schema)?;
    while let Some(message) = read_message(reader)? {
        decoder.accept(&message, None)?;
    }
    Ok(decoder.table)
}

pub fn read_arrow_file(
    reader: &mut (impl Read + Seek),
    schema: Option<&TableTy>,
) -> Result<VmTable, String> {
    read_arrow_file_with_input_schema(reader, schema.map(Into::into))
}

pub(crate) fn read_arrow_file_with_input_schema(
    reader: &mut (impl Read + Seek),
    schema: Option<super::InputSchema<'_>>,
) -> Result<VmTable, String> {
    let end = reader.seek(SeekFrom::End(0)).map_err(|e| e.to_string())?;
    if end < 18 {
        return Err("Arrow IPC file is too short".to_string());
    }
    reader.seek(SeekFrom::Start(0)).map_err(|e| e.to_string())?;
    let mut start = [0; 8];
    reader.read_exact(&mut start).map_err(|e| e.to_string())?;
    reader.seek(SeekFrom::End(-10)).map_err(|e| e.to_string())?;
    let mut trailer = [0; 10];
    reader.read_exact(&mut trailer).map_err(|e| e.to_string())?;
    if &start[..6] != MAGIC || &trailer[4..] != MAGIC {
        return Err("invalid Arrow IPC file magic".to_string());
    }
    let length = size(i64::from(u32_at(&trailer, 0)?), MAX_METADATA)?;
    let footer_offset = (end - 10)
        .checked_sub(length as u64)
        .filter(|&p| p >= 8)
        .ok_or("invalid Arrow file footer bounds")?;
    reader
        .seek(SeekFrom::Start(footer_offset))
        .map_err(|e| e.to_string())?;
    let footer_data = read_piece(reader, length)?;
    let footer = Fb::root(&footer_data)?;
    version(footer)?;
    let mut decoder = Decoder::new(read_schema(footer.required(1)?)?, schema)?;
    for (index, kind) in [(2, DICTIONARY), (3, RECORD)] {
        for block in footer.vector(index, 24)?.as_chunks::<24>().0 {
            let offset =
                u64::try_from(i64_at(block, 0)?).map_err(|_| "invalid Arrow file block offset")?;
            let meta = u32_at(block, 8)? as usize;
            let body = size(i64_at(block, 16)?, MAX_BODY)?;
            if offset < 8
                || offset > footer_offset
                || meta > MAX_METADATA + 8
                || (meta + body) as u64 > footer_offset - offset
            {
                return Err("invalid Arrow file block bounds".to_string());
            }
            reader
                .seek(SeekFrom::Start(offset))
                .map_err(|e| e.to_string())?;
            let message = read_message(&mut reader.take((meta + body) as u64))?
                .ok_or("missing Arrow file block")?;
            if message.body.len() != body || message.metadata.len() + message.prefix != meta {
                return Err("Arrow file block length mismatch".to_string());
            }
            decoder.accept(&message, Some(kind))?;
        }
    }
    Ok(decoder.table)
}

struct Decoder {
    fields: Vec<Field>,
    projection: Vec<Option<usize>>,
    dictionaries: HashMap<i64, Vec<Val>>,
    table: VmTable,
}

impl Decoder {
    fn new(fields: Vec<Field>, schema: Option<super::InputSchema<'_>>) -> Result<Self, String> {
        let cols = if let Some(schema) = schema {
            schema.table.cols.clone()
        } else {
            fields
                .iter()
                .map(|f| {
                    let mut ty = f.ty.scalar();
                    if f.nullable {
                        ty = ScalarTy::Option(Box::new(ty));
                    }
                    ColSpec {
                        name: f.name.clone(),
                        ty,
                        tags: TagSet::empty(),
                        bucketed: false,
                        agg_kind: AggKind::Raw,
                    }
                })
                .collect()
        };
        let mut projection = vec![None; fields.len()];
        for (i, col) in cols.iter().enumerate() {
            let source_name = schema.map_or(col.name.as_str(), |input| input.source_name(i));
            let index = fields
                .iter()
                .position(|f| f.name == source_name)
                .ok_or_else(|| format!("missing Arrow column `{}`", col.name))?;
            let actual = fields[index].ty.scalar();
            let expected = match &col.ty {
                ScalarTy::Option(inner) => inner.as_ref(),
                other => other,
            };
            if &actual != expected || projection[index].replace(i).is_some() {
                return Err(format!("Arrow schema mismatch for column `{}`", col.name));
            }
        }
        Ok(Self {
            fields,
            projection,
            dictionaries: HashMap::new(),
            table: VmTable {
                cols,
                batches: Vec::new(),
            },
        })
    }

    fn accept(&mut self, message: &Message, expected: Option<u8>) -> Result<(), String> {
        let header = Fb::root(&message.metadata)?;
        let kind = header.byte(1)?;
        if expected.is_some_and(|expected| expected != kind) {
            return Err("Arrow file block type mismatch".to_string());
        }
        let meta = header.required(2)?;
        match kind {
            DICTIONARY => {
                let id = meta.long(0)?;
                let mut types = self
                    .fields
                    .iter()
                    .filter(|f| f.dict.is_some_and(|d| d.id == id));
                let field = types.next().ok_or("unknown Arrow dictionary ID")?;
                if types.any(|f| f.ty != field.ty) {
                    return Err("conflicting Arrow dictionary types".to_string());
                }
                let mut batch = Record::new(meta.required(1)?, &message.body, 1)?;
                let values = batch.column(field.ty, None, true)?.into_values()?;
                batch.finish()?;
                if meta.byte(2)? != 0 {
                    let dict = self
                        .dictionaries
                        .get_mut(&id)
                        .ok_or("Arrow dictionary delta precedes base")?;
                    if dict.len() + values.len() > MAX_ROWS {
                        return Err("Arrow dictionary exceeds length limit".to_string());
                    }
                    dict.extend(values);
                } else if self.dictionaries.insert(id, values).is_some() && expected.is_some() {
                    return Err("Arrow file dictionary replacement is unsupported".to_string());
                }
            }
            RECORD => self.record(meta, &message.body)?,
            _ => return Err("unsupported Arrow IPC message type".to_string()),
        }
        Ok(())
    }

    fn record(&mut self, meta: Fb<'_>, body: &[u8]) -> Result<(), String> {
        let mut record = Record::new(meta, body, self.fields.len())?;
        let mut columns = vec![None; self.table.cols.len()];
        for (i, field) in self.fields.iter().enumerate() {
            let physical = field.dict.map_or(field.ty, |d| d.index);
            let Some(dest) = self.projection[i] else {
                record.skip_column(physical)?;
                continue;
            };
            let spec = &self.table.cols[dest];
            let dict = field
                .dict
                .map(|d| {
                    self.dictionaries
                        .get(&d.id)
                        .map(Vec::as_slice)
                        .ok_or("Arrow dictionary has not been initialized")
                })
                .transpose()?;
            let array = record.column(physical, dict, field.nullable)?;
            columns[dest] = Some(array.into_column(spec)?);
        }
        record.finish()?;
        let columns = columns
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or("missing Arrow columns")?;
        if record.rows <= BATCH_SIZE {
            self.table.batches.push(Batch {
                cols: columns,
                len: record.rows,
                selection: None,
                group_meta: None,
            });
        } else {
            for offset in (0..record.rows).step_by(BATCH_SIZE) {
                let len = BATCH_SIZE.min(record.rows - offset);
                self.table.batches.push(Batch {
                    cols: columns.iter().map(|c| c.slice(offset, len)).collect(),
                    len,
                    selection: None,
                    group_meta: None,
                });
            }
        }
        Ok(())
    }
}

struct Record<'a> {
    rows: usize,
    nodes: std::slice::Iter<'a, [u8; 16]>,
    buffers: std::slice::Iter<'a, [u8; 16]>,
    body: &'a [u8],
    compression: ArrowCompression,
    decoded_bytes: usize,
}

impl<'a> Record<'a> {
    fn new(meta: Fb<'a>, body: &'a [u8], fields: usize) -> Result<Self, String> {
        let rows = size(meta.long(0)?, MAX_ROWS)?;
        let nodes = meta.vector(1, 16)?.as_chunks::<16>().0.iter();
        let buffers = meta.vector(2, 16)?.as_chunks::<16>().0.iter();
        if nodes.len() != fields || !meta.vector(4, 8)?.is_empty() {
            return Err("invalid Arrow IPC field-node count".to_string());
        }
        let compression = match meta.table(3)? {
            None => ArrowCompression::Uncompressed,
            Some(c) if c.byte(1)? == 0 => match c.byte(0)? {
                0 => ArrowCompression::Lz4,
                1 => ArrowCompression::Zstd,
                _ => return Err("unsupported Arrow compression codec".to_string()),
            },
            Some(_) => return Err("unsupported Arrow compression method".to_string()),
        };
        Ok(Self {
            rows,
            nodes,
            buffers,
            body,
            compression,
            decoded_bytes: 0,
        })
    }

    fn finish(&self) -> Result<(), String> {
        if self.nodes.len() != 0 || self.buffers.len() != 0 {
            return Err("unexpected Arrow IPC batch metadata entries".to_string());
        }
        Ok(())
    }

    fn next_buffer(&mut self) -> Result<&'a [u8], String> {
        let slot = self.buffers.next().ok_or("missing Arrow IPC buffer")?;
        let offset = size(i64_at(slot, 0)?, self.body.len())?;
        let len = size(i64_at(slot, 8)?, self.body.len())?;
        bytes_at(self.body, offset, len)
    }

    fn next_decoded(&mut self) -> Result<Cow<'a, [u8]>, String> {
        let buffer = self.next_buffer()?;
        let bytes = decompress(buffer, self.compression, MAX_BODY - self.decoded_bytes)?;
        self.decoded_bytes += bytes.len();
        Ok(bytes)
    }

    fn skip_column(&mut self, ty: Type) -> Result<(), String> {
        self.nodes.next().ok_or("missing Arrow IPC node")?;
        self.next_buffer()?;
        self.next_buffer()?;
        if matches!(ty, Type::Bytes { .. }) {
            self.next_buffer()?;
        }
        Ok(())
    }

    fn column<'d>(
        &mut self,
        ty: Type,
        dictionary: Option<&'d [Val]>,
        nullable: bool,
    ) -> Result<Array<'a, 'd>, String> {
        let node = self.nodes.next().ok_or("missing Arrow IPC node")?;
        if size(i64_at(node, 0)?, self.rows)? != self.rows {
            return Err("Arrow IPC node length mismatch".to_string());
        }
        let nulls = size(i64_at(node, 8)?, self.rows)?;
        if !nullable && nulls != 0 {
            return Err("null in non-nullable Arrow IPC field".to_string());
        }
        let validity = self.next_decoded()?;
        let values = self.next_decoded()?;
        let payload = if matches!(ty, Type::Bytes { .. }) {
            self.next_decoded()?
        } else {
            Cow::Borrowed(&[][..])
        };
        if (!validity.is_empty() || nulls != 0) && validity.len() != self.rows.div_ceil(8) {
            return Err("Arrow validity bitmap length mismatch".to_string());
        }
        let available = Array {
            rows: self.rows,
            ty,
            nulls,
            validity,
            values,
            payload,
            dictionary,
        };
        available.validate()?;
        Ok(available)
    }
}

struct Array<'a, 'd> {
    rows: usize,
    ty: Type,
    nulls: usize,
    validity: Cow<'a, [u8]>,
    values: Cow<'a, [u8]>,
    payload: Cow<'a, [u8]>,
    dictionary: Option<&'d [Val]>,
}

fn bit(data: &[u8], i: usize) -> bool {
    data[i / 8] & (1 << (i % 8)) != 0
}

fn set_bit(data: &mut [u8], i: usize) {
    data[i / 8] |= 1 << (i % 8);
}

fn micros(timestamp: i64, unit: i16) -> Result<i64, String> {
    match unit {
        0 => timestamp.checked_mul(1_000_000),
        1 => timestamp.checked_mul(1_000),
        2 => Some(timestamp),
        3 => Some(timestamp.div_euclid(1000)),
        _ => return Err("invalid Arrow timestamp or duration unit".to_string()),
    }
    .ok_or_else(|| "Arrow timestamp or duration overflow".to_string())
}

fn arrow_integer(data: &[u8], bytes: usize, signed: bool, i: usize) -> Result<i64, String> {
    let mut raw = [0; 8];
    raw[..bytes].copy_from_slice(bytes_at(data, i * bytes, bytes)?);
    if signed && raw[bytes - 1] & 0x80 != 0 {
        raw[bytes..].fill(0xff);
    }
    if !signed && raw[7] & 0x80 != 0 {
        return Err("Arrow unsigned integer exceeds Dana Int range".to_string());
    }
    Ok(i64::from_le_bytes(raw))
}

impl Array<'_, '_> {
    fn validate(&self) -> Result<(), String> {
        let expected = match self.ty {
            Type::Bool => self.rows.div_ceil(8),
            Type::Int { bytes, .. } | Type::Float(bytes) | Type::Decimal { bytes, .. } => {
                self.rows * bytes
            }
            Type::Date { millis: false } => self.rows * 4,
            Type::Date { millis: true } | Type::Timestamp(_) | Type::Duration(_) => self.rows * 8,
            Type::Bytes { offsets, .. } => (self.rows + 1) * offsets,
        };
        if self.values.len() != expected && !(self.rows == 0 && self.values.is_empty()) {
            return Err("Arrow values buffer length mismatch".to_string());
        }
        if !self.validity.is_empty() {
            let full = self.rows / 8;
            let mut valid = self.validity[..full]
                .iter()
                .map(|b| b.count_ones() as usize)
                .sum::<usize>();
            if !self.rows.is_multiple_of(8) {
                valid +=
                    (self.validity[full] & (0xff >> (8 - self.rows % 8))).count_ones() as usize;
            }
            if valid != self.rows - self.nulls {
                return Err("Arrow validity bitmap disagrees with null count".to_string());
            }
        }
        Ok(())
    }

    fn valid(&self, row: usize) -> bool {
        self.validity.is_empty() || bit(&self.validity, row)
    }

    fn value(&self, i: usize) -> Result<Val, String> {
        let values = &self.values;
        Ok(match self.ty {
            Type::Int { bytes, signed } => {
                let n = arrow_integer(values, bytes, signed, i)?;
                if let Some(dict) = self.dictionary {
                    let index = size(n, dict.len())?;
                    dict.get(index)
                        .cloned()
                        .ok_or("Arrow dictionary index out of range")?
                } else {
                    Val::Int(BigInt::from(n))
                }
            }
            Type::Float(4) => Val::Float(Float64::from_f64(f64::from(f32::from_le_bytes(word(
                values,
                i * 4,
            )?)))),
            Type::Float(_) => {
                Val::Float(Float64::from_f64(f64::from_le_bytes(word(values, i * 8)?)))
            }
            Type::Bool => Val::Bool(bit(values, i)),
            Type::Decimal { bytes, scale } => {
                let raw = bytes_at(values, i * bytes, bytes)?;
                let sign = if raw[bytes - 1] & 0x80 == 0 { 0 } else { 0xff };
                let mut data = [sign; 32];
                data[..bytes].copy_from_slice(raw);
                let mut n = BigInt::from(i128::from_le_bytes(word(&data, 16)?));
                n = n * BigInt::from(1i128 << 64) * BigInt::from(1i128 << 64)
                    + BigInt::from(u64::from_le_bytes(word(&data, 8)?)) * BigInt::from(1i128 << 64)
                    + BigInt::from(u64::from_le_bytes(word(&data, 0)?));
                let pow = (0..(18 - scale).unsigned_abs())
                    .fold(BigInt::from(1i64), |n, _| n * BigInt::from(10i64));
                if scale > 18 {
                    let (div, rem) = n
                        .div_rem_euclid(&pow)
                        .ok_or("invalid Arrow decimal scale")?;
                    if !rem.is_zero() {
                        return Err("Arrow decimal exceeds Dana scale".to_string());
                    }
                    n = div;
                } else {
                    n = n * pow;
                }
                let n = n
                    .to_i128()
                    .filter(|&n| n != i128::MIN)
                    .ok_or("Arrow decimal exceeds Dana range")?;
                Val::Decimal(BigInt::from(n))
            }
            Type::Bytes { offsets, utf8 } => {
                let start = size(arrow_integer(values, offsets, true, i)?, self.payload.len())?;
                let end = size(
                    arrow_integer(values, offsets, true, i + 1)?,
                    self.payload.len(),
                )?;
                let raw = self
                    .payload
                    .get(start..end)
                    .ok_or("invalid Arrow byte array offsets")?;
                if utf8 {
                    Val::Text(
                        std::str::from_utf8(raw)
                            .map_err(|_| "invalid Arrow UTF-8 data")?
                            .to_owned(),
                    )
                } else {
                    Val::Bytes(raw.to_vec())
                }
            }
            Type::Date { millis } => {
                let days = if millis {
                    i64_at(values, i * 8)?.div_euclid(86_400_000)
                } else {
                    i64::from(i32::from_le_bytes(word(values, i * 4)?))
                };
                Val::Date(BigInt::from(days))
            }
            Type::Timestamp(unit) => {
                Val::Timestamp(BigInt::from(micros(i64_at(values, i * 8)?, unit)?))
            }
            Type::Duration(unit) => {
                Val::Duration(BigInt::from(micros(i64_at(values, i * 8)?, unit)?))
            }
        })
    }

    fn into_values(self) -> Result<Vec<Val>, String> {
        (0..self.rows)
            .map(|i| {
                if self.valid(i) {
                    self.value(i)
                } else {
                    Ok(Val::OptNone)
                }
            })
            .collect()
    }

    fn into_column(self, spec: &ColSpec) -> Result<Column, String> {
        let optional = spec.ty.is_option();
        if self.nulls != 0 && !optional {
            return Err(format!("null in required Arrow column `{}`", spec.name));
        }
        if self.dictionary.is_none() {
            let data = match self.ty {
                Type::Int {
                    bytes: 8,
                    signed: true,
                } => Some(ColumnData::Int(
                    self.values
                        .as_chunks::<8>()
                        .0
                        .iter()
                        .copied()
                        .map(i64::from_le_bytes)
                        .collect(),
                )),
                Type::Float(8) => Some(ColumnData::Float(
                    self.values
                        .as_chunks::<8>()
                        .0
                        .iter()
                        .copied()
                        .map(u64::from_le_bytes)
                        .collect(),
                )),
                Type::Bool => Some(ColumnData::Bool(
                    (0..self.rows)
                        .map(|i| u8::from(bit(&self.values, i)))
                        .collect(),
                )),
                Type::Date { millis: false } => Some(ColumnData::Date(
                    self.values
                        .as_chunks::<4>()
                        .0
                        .iter()
                        .map(|&b| i64::from(i32::from_le_bytes(b)))
                        .collect(),
                )),
                Type::Timestamp(2) => Some(ColumnData::Timestamp(
                    self.values
                        .as_chunks::<8>()
                        .0
                        .iter()
                        .copied()
                        .map(i64::from_le_bytes)
                        .collect(),
                )),
                Type::Duration(2) => Some(ColumnData::Duration(
                    self.values
                        .as_chunks::<8>()
                        .0
                        .iter()
                        .copied()
                        .map(i64::from_le_bytes)
                        .collect(),
                )),
                Type::Decimal {
                    bytes: 16,
                    scale: 18,
                } => {
                    let mut out = Vec::with_capacity(self.rows);
                    for (i, &raw) in self.values.as_chunks::<16>().0.iter().enumerate() {
                        let n = if self.valid(i) {
                            i128::from_le_bytes(raw)
                        } else {
                            0
                        };
                        if n == i128::MIN {
                            return Err("Arrow decimal exceeds Dana range".to_string());
                        }
                        out.push(n);
                    }
                    Some(ColumnData::Decimal(out.into()))
                }
                Type::Bytes { offsets, utf8 } => {
                    let mut positions = Vec::with_capacity(self.rows + 1);
                    let mut data = Vec::new();
                    positions.push(0);
                    for i in 0..self.rows {
                        let start = size(
                            arrow_integer(&self.values, offsets, true, i)?,
                            self.payload.len(),
                        )?;
                        let end = size(
                            arrow_integer(&self.values, offsets, true, i + 1)?,
                            self.payload.len(),
                        )?;
                        let raw = self
                            .payload
                            .get(start..end)
                            .ok_or("invalid Arrow byte array offsets")?;
                        if self.valid(i) {
                            if utf8 {
                                std::str::from_utf8(raw).map_err(|_| "invalid Arrow UTF-8 data")?;
                            }
                            data.extend_from_slice(raw);
                        }
                        positions.push(data.len());
                    }
                    Some(if utf8 {
                        ColumnData::Text {
                            offsets: positions.into(),
                            data: data.into(),
                        }
                    } else {
                        ColumnData::Bytes {
                            offsets: positions.into(),
                            data: data.into(),
                        }
                    })
                }
                _ => None,
            };
            if let Some(data) = data {
                let validity = optional.then(|| {
                    let mut bitmap = NullBitmapBuilder::with_capacity(self.rows);
                    for i in 0..self.rows {
                        bitmap.push(self.valid(i));
                    }
                    bitmap.finish()
                });
                return Ok(Column {
                    spec: spec.clone(),
                    data,
                    validity,
                });
            }
        }
        let mut expanded = 0usize;
        let mut values = Vec::with_capacity(self.rows.min(65_536));
        for i in 0..self.rows {
            let value = if self.valid(i) {
                self.value(i)?
            } else {
                Val::OptNone
            };
            expanded += match &value {
                Val::Text(s) => s.len(),
                Val::Bytes(b) => b.len(),
                _ => 0,
            };
            if expanded > MAX_BODY {
                return Err("expanded Arrow dictionary exceeds size limit".to_string());
            }
            values.push(value);
        }
        if optional {
            for val in &mut values {
                if !matches!(val, Val::OptNone) {
                    *val = Val::OptSome(Box::new(std::mem::replace(val, Val::OptNone)));
                }
            }
        }
        if !optional && values.iter().any(|v| matches!(v, Val::OptNone)) {
            return Err(format!("null in required Arrow column `{}`", spec.name));
        }
        Ok(Column::from_vals(spec.clone(), &values))
    }
}

fn decompress(data: &[u8], codec: ArrowCompression, limit: usize) -> Result<Cow<'_, [u8]>, String> {
    if codec == ArrowCompression::Uncompressed || data.is_empty() {
        size(data.len() as i64, limit)?;
        return Ok(Cow::Borrowed(data));
    }
    let length = i64_at(data, 0)?;
    let payload = &data[8..];
    if length == -1 {
        size(payload.len() as i64, limit)?;
        return Ok(Cow::Borrowed(payload));
    }
    let len = size(length, limit)?;
    let bytes = match codec {
        ArrowCompression::Lz4 => decode_lz4_frame(payload, len)?,
        ArrowCompression::Zstd => {
            if let Some(bytes) = zstd_decompress_block(payload, len).map_err(|e| e.to_string())? {
                bytes
            } else {
                let reader = ZstdReader::new(Cursor::new(payload)).map_err(|e| e.to_string())?;
                let mut bytes = Vec::with_capacity(len.min(64 * 1024));
                reader
                    .take((len + 1) as u64)
                    .read_to_end(&mut bytes)
                    .map_err(|e| e.to_string())?;
                bytes
            }
        }
        ArrowCompression::Uncompressed => return Err("missing Arrow compression codec".to_string()),
    };
    if bytes.len() != len {
        return Err("Arrow IPC decompressed length mismatch".to_string());
    }
    Ok(Cow::Owned(bytes))
}

fn xxhash32(data: &[u8]) -> u32 {
    const P1: u32 = 2_654_435_761;
    const P2: u32 = 2_246_822_519;
    const P3: u32 = 3_266_489_917;
    const P4: u32 = 668_265_263;
    const P5: u32 = 374_761_393;
    let (chunks, mut tail) = data.as_chunks::<16>();
    let mut hash = if chunks.is_empty() {
        P5
    } else {
        let mut acc = [P1.wrapping_add(P2), P2, 0, 0u32.wrapping_sub(P1)];
        for chunk in chunks {
            for (value, &raw) in acc.iter_mut().zip(chunk.as_chunks::<4>().0) {
                *value = value
                    .wrapping_add(u32::from_le_bytes(raw).wrapping_mul(P2))
                    .rotate_left(13)
                    .wrapping_mul(P1);
            }
        }
        acc[0]
            .rotate_left(1)
            .wrapping_add(acc[1].rotate_left(7))
            .wrapping_add(acc[2].rotate_left(12))
            .wrapping_add(acc[3].rotate_left(18))
    };
    hash = hash.wrapping_add(data.len() as u32);
    while let Some((raw, remainder)) = tail.split_first_chunk::<4>() {
        hash = hash
            .wrapping_add(u32::from_le_bytes(*raw).wrapping_mul(P3))
            .rotate_left(17)
            .wrapping_mul(P4);
        tail = remainder;
    }
    for &byte in tail {
        hash = hash
            .wrapping_add(u32::from(byte).wrapping_mul(P5))
            .rotate_left(11)
            .wrapping_mul(P1);
    }
    hash ^= hash >> 15;
    hash = hash.wrapping_mul(P2);
    hash ^= hash >> 13;
    hash = hash.wrapping_mul(P3);
    hash ^ (hash >> 16)
}

fn decode_lz4_frame(data: &[u8], expected: usize) -> Result<Vec<u8>, String> {
    if u32_at(data, 0)? != 0x184d2204 {
        return Err("invalid Arrow LZ4 frame magic".to_string());
    }
    let [flags, block_size] = word(data, 4)?;
    if flags & 0xe3 != 0x60 || block_size & 0x8f != 0 {
        return Err("unsupported Arrow LZ4 frame flags".to_string());
    }
    let block_limit = match block_size >> 4 {
        4 => 64 * 1024,
        5 => 256 * 1024,
        6 => 1024 * 1024,
        7 => 4 * 1024 * 1024,
        _ => return Err("invalid Arrow LZ4 block size".to_string()),
    };
    let mut pos = 6;
    if flags & 8 != 0 {
        if i64_at(data, pos)? != expected as i64 {
            return Err("Arrow LZ4 frame size mismatch".to_string());
        }
        pos += 8;
    }
    if bytes_at(data, pos, 1)?[0] != (xxhash32(&data[4..pos]) >> 8) as u8 {
        return Err("invalid Arrow LZ4 header checksum".to_string());
    }
    pos += 1;
    let mut output = Vec::with_capacity(expected.min(64 * 1024));
    loop {
        let descriptor = u32_at(data, pos)?;
        pos += 4;
        if descriptor == 0 {
            break;
        }
        let len = (descriptor & 0x7fff_ffff) as usize;
        if len == 0 || len > block_limit {
            return Err("invalid Arrow LZ4 block length".to_string());
        }
        let block = bytes_at(data, pos, len)?;
        pos += len;
        if flags & 16 != 0 {
            if u32_at(data, pos)? != xxhash32(block) {
                return Err("invalid Arrow LZ4 block checksum".to_string());
            }
            pos += 4;
        }
        if descriptor >> 31 == 0 {
            let limit = expected.min(output.len() + block_limit);
            lz4_block_into(block, &mut output, limit)?;
        } else {
            if len > expected.saturating_sub(output.len()) {
                return Err("Arrow LZ4 data exceeds expected size".to_string());
            }
            output.extend_from_slice(block);
        }
    }
    if flags & 4 != 0 {
        if u32_at(data, pos)? != xxhash32(&output) {
            return Err("invalid Arrow LZ4 content checksum".to_string());
        }
        pos += 4;
    }
    if pos != data.len() {
        return Err("unexpected trailing bytes in Arrow LZ4 frame".to_string());
    }
    Ok(output)
}

fn lz4_block(data: &[u8]) -> Vec<u8> {
    fn append_length(out: &mut Vec<u8>, len: usize) {
        if len >= 15 {
            out.resize(out.len() + (len - 15) / 255, 255);
            out.push(((len - 15) % 255) as u8);
        }
    }
    let mut latest = vec![usize::MAX; 4096];
    let mut out = Vec::new();
    let mut start = 0;
    let mut cursor = 0;
    while cursor + 12 <= data.len() {
        let pattern = u32::from_le_bytes([
            data[cursor],
            data[cursor + 1],
            data[cursor + 2],
            data[cursor + 3],
        ]);
        let hash = (pattern.wrapping_mul(2_654_435_761) >> 20) as usize;
        let previous = std::mem::replace(&mut latest[hash], cursor);
        if previous == usize::MAX
            || cursor - previous > usize::from(u16::MAX)
            || data[previous..previous + 4] != data[cursor..cursor + 4]
        {
            cursor += 1;
            continue;
        }
        let mut run = 4;
        while cursor + run + 5 < data.len() && data[previous + run] == data[cursor + run] {
            run += 1;
        }
        let literals = cursor - start;
        out.push(((literals.min(15) as u8) << 4) | (run - 4).min(15) as u8);
        append_length(&mut out, literals);
        out.extend_from_slice(&data[start..cursor]);
        out.extend_from_slice(&((cursor - previous) as u16).to_le_bytes());
        append_length(&mut out, run - 4);
        cursor += run;
        start = cursor;
    }
    let len = data.len() - start;
    out.push((len.min(15) as u8) << 4);
    append_length(&mut out, len);
    out.extend_from_slice(&data[start..]);
    out
}

fn lz4_frame(data: &[u8]) -> Vec<u8> {
    let descriptor = [0x60, 0x40];
    let mut output = 0x184d2204u32.to_le_bytes().to_vec();
    output.extend_from_slice(&descriptor);
    output.push((xxhash32(&descriptor) >> 8) as u8);
    for block in data.chunks(64 * 1024) {
        let compressed = lz4_block(block);
        if compressed.len() < block.len() {
            output.extend_from_slice(&(compressed.len() as u32).to_le_bytes());
            output.extend_from_slice(&compressed);
        } else {
            output.extend_from_slice(&(0x8000_0000 | block.len() as u32).to_le_bytes());
            output.extend_from_slice(block);
        }
    }
    output.extend_from_slice(&[0; 4]);
    output
}

fn align(data: &mut Vec<u8>, alignment: usize) {
    data.resize(data.len().next_multiple_of(alignment), 0);
}

struct Flat(Vec<u8>);

impl Flat {
    fn new() -> Self {
        Self(vec![0; 4])
    }

    fn put(&mut self, pos: usize, data: &[u8]) {
        self.0[pos..pos + data.len()].copy_from_slice(data);
    }

    fn link(&mut self, pos: usize, target: usize) -> Result<(), String> {
        let offset = target
            .checked_sub(pos)
            .and_then(|x| u32::try_from(x).ok())
            .ok_or("Arrow FlatBuffer offset overflow")?;
        self.put(pos, &offset.to_le_bytes());
        Ok(())
    }

    fn table(&mut self, layouts: &[u8]) -> (usize, Vec<usize>) {
        align(&mut self.0, 2);
        let vtable = self.0.len();
        let mut positions = Vec::with_capacity(layouts.len());
        let mut size = 4usize;
        let mut alignment = 4;
        for &width in layouts {
            let width = usize::from(width);
            if width == 0 {
                positions.push(0u16);
            } else {
                alignment = alignment.max(width);
                size = size.next_multiple_of(width);
                positions.push(size as u16);
                size += width;
            }
        }
        self.0
            .extend_from_slice(&((4 + 2 * positions.len()) as u16).to_le_bytes());
        self.0.extend_from_slice(&(size as u16).to_le_bytes());
        for &position in &positions {
            self.0.extend_from_slice(&position.to_le_bytes());
        }
        align(&mut self.0, alignment);
        let object = self.0.len();
        self.0.resize(object + size, 0);
        self.put(object, &((object - vtable) as i32).to_le_bytes());
        (
            object,
            positions
                .into_iter()
                .map(|p| object + usize::from(p))
                .collect(),
        )
    }

    fn vector(&mut self, count: usize, width: usize, alignment: usize) -> Result<usize, String> {
        align(&mut self.0, 4);
        while !(self.0.len() + 4).is_multiple_of(alignment) {
            self.0.extend_from_slice(&[0; 4]);
        }
        let start = self.0.len();
        let end = count
            .checked_mul(width)
            .and_then(|n| start.checked_add(4 + n))
            .filter(|&n| n <= MAX_METADATA)
            .ok_or("Arrow vector exceeds metadata limit")?;
        self.0.resize(end, 0);
        self.put(start, &(count as u32).to_le_bytes());
        Ok(start)
    }

    fn string(&mut self, value: &str) -> Result<usize, String> {
        let start = self.vector(value.len(), 1, 1)?;
        self.put(start + 4, value.as_bytes());
        self.0.push(0);
        Ok(start)
    }

    fn finish(mut self, root: usize) -> Result<Vec<u8>, String> {
        self.link(0, root)?;
        align(&mut self.0, 8);
        if self.0.len() > MAX_METADATA {
            return Err("Arrow metadata exceeds size limit".to_string());
        }
        Ok(self.0)
    }
}

fn write_type(flat: &mut Flat, ty: Type) -> Result<(u8, usize), String> {
    Ok(match ty {
        Type::Int { bytes, signed } => {
            let (table, fields) = flat.table(&[4, 1]);
            flat.put(fields[0], &((bytes * 8) as i32).to_le_bytes());
            flat.put(fields[1], &[u8::from(signed)]);
            (2, table)
        }
        Type::Float(_) => {
            let (table, fields) = flat.table(&[2]);
            flat.put(fields[0], &2i16.to_le_bytes());
            (3, table)
        }
        Type::Bytes { utf8, .. } => (if utf8 { 5 } else { 4 }, flat.table(&[]).0),
        Type::Bool => (6, flat.table(&[]).0),
        Type::Decimal { bytes, scale } => {
            let (table, fields) = flat.table(&[4, 4, 4]);
            flat.put(
                fields[0],
                &(if bytes == 16 { 38i32 } else { 39i32 }).to_le_bytes(),
            );
            flat.put(fields[1], &scale.to_le_bytes());
            flat.put(fields[2], &((bytes * 8) as i32).to_le_bytes());
            (7, table)
        }
        Type::Date { .. } => (8, flat.table(&[2]).0),
        Type::Timestamp(unit) => {
            let (table, fields) = flat.table(&[2, 4]);
            flat.put(fields[0], &unit.to_le_bytes());
            let timezone = flat.string("UTC")?;
            flat.link(fields[1], timezone)?;
            (10, table)
        }
        Type::Duration(unit) => {
            let (table, fields) = flat.table(&[2]);
            flat.put(fields[0], &unit.to_le_bytes());
            (18, table)
        }
    })
}

fn write_schema(flat: &mut Flat, fields: &[Field]) -> Result<usize, String> {
    let (schema, slots) = flat.table(&[0, 4]);
    let vector = flat.vector(fields.len(), 4, 4)?;
    flat.link(slots[1], vector)?;
    for (i, field) in fields.iter().enumerate() {
        let (table, slots) = flat.table(&[4, 1, 1, 4, if field.dict.is_some() { 4 } else { 0 }]);
        flat.link(vector + 4 + i * 4, table)?;
        let name = flat.string(&field.name)?;
        flat.link(slots[0], name)?;
        flat.put(slots[1], &[u8::from(field.nullable)]);
        let (discriminant, ty) = write_type(flat, field.ty)?;
        flat.put(slots[2], &[discriminant]);
        flat.link(slots[3], ty)?;
        if let Some(dict) = field.dict {
            let (table, fields) = flat.table(&[8, 4]);
            flat.put(fields[0], &dict.id.to_le_bytes());
            let (_, index) = write_type(flat, dict.index)?;
            flat.link(fields[1], index)?;
            flat.link(slots[4], table)?;
        }
    }
    Ok(schema)
}

#[derive(Default)]
struct Body {
    bytes: Vec<u8>,
    buffers: Vec<(i64, i64)>,
    nodes: Vec<(i64, i64)>,
}

impl Body {
    fn push(&mut self, raw: &[u8], codec: ArrowCompression) -> Result<(), String> {
        if raw.len() > MAX_BODY {
            return Err("Arrow buffer exceeds size limit".to_string());
        }
        align(&mut self.bytes, 8);
        let start = self.bytes.len();
        if !raw.is_empty() && codec != ArrowCompression::Uncompressed {
            let compressed = match codec {
                ArrowCompression::Lz4 => lz4_frame(raw),
                ArrowCompression::Zstd => zstd_compress_block(raw, 3).map_err(|e| e.to_string())?,
                ArrowCompression::Uncompressed => Vec::new(),
            };
            if codec == ArrowCompression::Lz4 || compressed.len() < raw.len() {
                self.bytes
                    .extend_from_slice(&(raw.len() as i64).to_le_bytes());
                self.bytes.extend_from_slice(&compressed);
            } else {
                self.bytes.extend_from_slice(&(-1i64).to_le_bytes());
                self.bytes.extend_from_slice(raw);
            }
        } else {
            self.bytes.extend_from_slice(raw);
        }
        self.buffers
            .push((start as i64, (self.bytes.len() - start) as i64));
        if self.bytes.len() > MAX_BODY {
            return Err("Arrow batch exceeds size limit".to_string());
        }
        Ok(())
    }
}

struct WriteDictionary<'a> {
    indices: HashMap<&'a [u8], u32>,
    entries: Vec<&'a [u8]>,
}

fn dictionary_for(table: &VmTable, ci: usize) -> Option<WriteDictionary<'_>> {
    let mut indices = HashMap::new();
    let mut entries = Vec::new();
    let mut input_bytes = 0usize;
    let mut unique_bytes = 0usize;
    for batch in &table.batches {
        let column = batch.cols.get(ci)?;
        for i in batch.active_indices().into_iter().map(usize::from) {
            if i >= column.len() {
                return None;
            }
            if column.is_null(i) {
                continue;
            }
            let bytes = bytes_at_row(column, i)?;
            input_bytes = input_bytes.checked_add(bytes.len())?;
            if let std::collections::hash_map::Entry::Vacant(entry) = indices.entry(bytes) {
                unique_bytes = unique_bytes.checked_add(bytes.len() + 4)?;
                if entries.len() == 4096 || unique_bytes > 1024 * 1024 {
                    return None;
                }
                entry.insert(entries.len() as u32);
                entries.push(bytes);
            }
        }
    }
    (input_bytes > unique_bytes + 128).then_some(WriteDictionary { indices, entries })
}

fn bytes_at_row(column: &Column, row: usize) -> Option<&[u8]> {
    match &column.data {
        ColumnData::Text { offsets, data } | ColumnData::Bytes { offsets, data } => {
            data.get(*offsets.get(row)?..*offsets.get(row + 1)?)
        }
        _ => None,
    }
}

fn encode_column(
    body: &mut Body,
    col: &Column,
    field: &Field,
    rows: &[u16],
    codec: ArrowCompression,
    dictionary: Option<&WriteDictionary<'_>>,
) -> Result<(), String> {
    let mut valid = vec![0; rows.len().div_ceil(8)];
    let mut nulls = 0;
    for (i, &row) in rows.iter().enumerate() {
        if col.is_null(usize::from(row)) {
            nulls += 1;
        } else {
            set_bit(&mut valid, i);
        }
    }
    if nulls != 0 && !field.nullable {
        return Err(format!("null in required Arrow column `{}`", field.name));
    }
    body.nodes.push((rows.len() as i64, nulls));
    body.push(if nulls == 0 { &[] } else { &valid }, codec)?;
    let mut values = Vec::new();
    if let Some(dictionary) = dictionary {
        for (i, &row) in rows.iter().enumerate() {
            let index = if bit(&valid, i) {
                let value =
                    bytes_at_row(col, usize::from(row)).ok_or("invalid Arrow dictionary input")?;
                *dictionary
                    .indices
                    .get(value)
                    .ok_or("missing Arrow dictionary value")?
            } else {
                0
            };
            values.extend_from_slice(&index.to_le_bytes());
        }
        return body.push(&values, codec);
    }
    let mut payload = Vec::new();
    match (&col.data, field.ty) {
        (ColumnData::Int(data), Type::Int { .. })
        | (ColumnData::Timestamp(data), Type::Timestamp(_))
        | (ColumnData::Duration(data), Type::Duration(_)) => {
            for &i in rows {
                values.extend_from_slice(&data[usize::from(i)].to_le_bytes());
            }
        }
        (ColumnData::Float(data), Type::Float(_)) => {
            for &i in rows {
                values.extend_from_slice(&data[usize::from(i)].to_le_bytes());
            }
        }
        (ColumnData::Decimal(data), Type::Decimal { bytes, .. }) => {
            for &i in rows {
                let n = data[usize::from(i)];
                values.extend_from_slice(&n.to_le_bytes());
                if bytes == 32 {
                    values.extend_from_slice(&[if n < 0 { 0xff } else { 0 }; 16]);
                }
            }
        }
        (ColumnData::Date(data), Type::Date { .. }) => {
            for &i in rows {
                let date = i32::try_from(data[usize::from(i)])
                    .map_err(|_| "Dana date exceeds Arrow Date32 range")?;
                values.extend_from_slice(&date.to_le_bytes());
            }
        }
        (ColumnData::Bool(data), Type::Bool) => {
            values.resize(rows.len().div_ceil(8), 0);
            for (i, &row) in rows.iter().enumerate() {
                if data[usize::from(row)] != 0 {
                    set_bit(&mut values, i);
                }
            }
        }
        (
            ColumnData::Text { offsets, data } | ColumnData::Bytes { offsets, data },
            Type::Bytes { .. },
        ) => {
            values.extend_from_slice(&0i32.to_le_bytes());
            for &idx in rows {
                let i = usize::from(idx);
                payload.extend_from_slice(&data[offsets[i]..offsets[i + 1]]);
                let end = i32::try_from(payload.len())
                    .map_err(|_| "Arrow binary buffer offset overflow")?;
                values.extend_from_slice(&end.to_le_bytes());
            }
        }
        _ => {
            return Err(format!(
                "invalid storage type for Arrow column `{}`",
                field.name
            ));
        }
    }
    body.push(&values, codec)?;
    if matches!(field.ty, Type::Bytes { .. }) {
        body.push(&payload, codec)?;
    }
    Ok(())
}

fn pairs(flat: &mut Flat, values: &[(i64, i64)]) -> Result<usize, String> {
    let start = flat.vector(values.len(), 16, 8)?;
    for (i, (x, y)) in values.iter().enumerate() {
        flat.put(start + 4 + i * 16, &x.to_le_bytes());
        flat.put(start + 12 + i * 16, &y.to_le_bytes());
    }
    Ok(start)
}

fn write_record(
    flat: &mut Flat,
    body: &Body,
    rows: usize,
    codec: ArrowCompression,
) -> Result<usize, String> {
    let (record, slots) = flat.table(&[
        8,
        4,
        4,
        if codec == ArrowCompression::Uncompressed {
            0
        } else {
            4
        },
    ]);
    flat.put(slots[0], &(rows as i64).to_le_bytes());
    let nodes = pairs(flat, &body.nodes)?;
    flat.link(slots[1], nodes)?;
    let buffers = pairs(flat, &body.buffers)?;
    flat.link(slots[2], buffers)?;
    if codec != ArrowCompression::Uncompressed {
        let (compression, fields) = flat.table(&[1]);
        flat.put(fields[0], &[u8::from(codec == ArrowCompression::Zstd)]);
        flat.link(slots[3], compression)?;
    }
    Ok(record)
}

fn metadata(
    kind: u8,
    body_len: usize,
    build: impl FnOnce(&mut Flat) -> Result<usize, String>,
) -> Result<Vec<u8>, String> {
    let mut flat = Flat::new();
    let (message, slots) = flat.table(&[2, 1, 4, 8]);
    flat.put(slots[0], &V5.to_le_bytes());
    flat.put(slots[1], &[kind]);
    flat.put(slots[3], &(body_len as i64).to_le_bytes());
    let header = build(&mut flat)?;
    flat.link(slots[2], header)?;
    flat.finish(message)
}

fn frame(writer: &mut impl Write, metadata: &[u8], body: &[u8]) -> Result<(), String> {
    writer
        .write_all(&[255; 4])
        .and_then(|()| writer.write_all(&(metadata.len() as u32).to_le_bytes()))
        .and_then(|()| writer.write_all(metadata))
        .and_then(|()| writer.write_all(body))
        .map_err(|e| e.to_string())
}

pub fn write_arrow_bytes(
    table: &VmTable,
    framing: ArrowFraming,
    codec: ArrowCompression,
) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    write_arrow(&mut out, table, framing, codec)?;
    Ok(out)
}

pub fn write_arrow(
    writer: &mut impl Write,
    table: &VmTable,
    framing: ArrowFraming,
    codec: ArrowCompression,
) -> Result<(), String> {
    let mut fields = Vec::with_capacity(table.cols.len());
    let mut dictionaries = Vec::with_capacity(table.cols.len());
    let mut names = HashSet::new();
    for (ci, col) in table.cols.iter().enumerate() {
        if !names.insert(&col.name) {
            return Err("duplicate Arrow column name".to_string());
        }
        let (scalar, nullable) = match &col.ty {
            ScalarTy::Option(inner) => (inner.as_ref(), true),
            ty => (ty, false),
        };
        let mut ty = Type::from_scalar(scalar)?;
        if scalar == &ScalarTy::Decimal
            && table.batches.iter().any(|batch| {
                let Some(Column {
                    data: ColumnData::Decimal(values),
                    ..
                }) = batch.cols.get(ci)
                else {
                    return false;
                };
                values.iter().any(|n| n.unsigned_abs() >= 10u128.pow(38))
            })
        {
            ty = Type::Decimal {
                bytes: 32,
                scale: 18,
            };
        }
        let dictionary = if matches!(ty, Type::Bytes { .. }) {
            dictionary_for(table, ci)
        } else {
            None
        };
        fields.push(Field {
            name: col.name.clone(),
            ty,
            nullable,
            dict: dictionary.as_ref().map(|_| Dictionary {
                id: ci as i64,
                index: Type::Int {
                    bytes: 4,
                    signed: true,
                },
            }),
        });
        dictionaries.push(dictionary);
    }
    let mut offset = 0i64;
    if framing == ArrowFraming::File {
        writer.write_all(b"ARROW1\0\0").map_err(|e| e.to_string())?;
        offset = 8;
    }
    let schema = metadata(SCHEMA, 0, |flat| write_schema(flat, &fields))?;
    frame(writer, &schema, &[])?;
    offset += 8 + schema.len() as i64;
    let mut dictionary_blocks = Vec::new();
    for (field, dictionary) in fields.iter().zip(&dictionaries) {
        if let (Some(dict), Some(dictionary)) = (field.dict, dictionary) {
            let rows = dictionary.entries.len();
            let mut body = Body::default();
            let mut offsets = vec![0; 4];
            let mut bytes = Vec::new();
            for entry in &dictionary.entries {
                bytes.extend_from_slice(entry);
                offsets.extend_from_slice(&(bytes.len() as i32).to_le_bytes());
            }
            body.nodes.push((rows as i64, 0));
            body.push(&[], codec)?;
            body.push(&offsets, codec)?;
            body.push(&bytes, codec)?;
            align(&mut body.bytes, 8);
            let meta = metadata(DICTIONARY, body.bytes.len(), |flat| {
                let (table, slots) = flat.table(&[8, 4]);
                flat.put(slots[0], &dict.id.to_le_bytes());
                let record = write_record(flat, &body, rows, codec)?;
                flat.link(slots[1], record)?;
                Ok(table)
            })?;
            frame(writer, &meta, &body.bytes)?;
            let meta_size = (meta.len() + 8) as i32;
            if framing == ArrowFraming::File {
                dictionary_blocks.push((offset, meta_size, body.bytes.len() as i64));
            }
            offset += i64::from(meta_size) + body.bytes.len() as i64;
        }
    }
    let mut blocks = Vec::new();
    for batch in &table.batches {
        if batch.len > usize::from(u16::MAX) + 1
            || batch.cols.len() != fields.len()
            || batch.cols.iter().any(|c| c.len() != batch.len)
        {
            return Err("invalid batch dimensions for Arrow IPC write".to_string());
        }
        let rows = batch.active_indices();
        if rows.iter().any(|&i| usize::from(i) >= batch.len) {
            return Err("invalid selection index for Arrow IPC write".to_string());
        }
        let mut body = Body::default();
        for ((column, field), dictionary) in batch.cols.iter().zip(&fields).zip(&dictionaries) {
            encode_column(&mut body, column, field, &rows, codec, dictionary.as_ref())?;
        }
        align(&mut body.bytes, 8);
        let meta = metadata(RECORD, body.bytes.len(), |flat| {
            write_record(flat, &body, rows.len(), codec)
        })?;
        frame(writer, &meta, &body.bytes)?;
        let meta_size = (meta.len() + 8) as i32;
        if framing == ArrowFraming::File {
            blocks.push((offset, meta_size, body.bytes.len() as i64));
        }
        offset += i64::from(meta_size) + body.bytes.len() as i64;
    }
    frame(writer, &[], &[])?;
    if framing == ArrowFraming::File {
        let mut flat = Flat::new();
        let (footer, slots) = flat.table(&[2, 4, 4, 4]);
        flat.put(slots[0], &V5.to_le_bytes());
        let schema = write_schema(&mut flat, &fields)?;
        flat.link(slots[1], schema)?;
        for (slot, blocks) in [(slots[2], dictionary_blocks), (slots[3], blocks)] {
            let vector = flat.vector(blocks.len(), 24, 8)?;
            flat.link(slot, vector)?;
            for (i, (offset, meta, body)) in blocks.into_iter().enumerate() {
                let start = vector + 4 + i * 24;
                flat.put(start, &offset.to_le_bytes());
                flat.put(start + 8, &meta.to_le_bytes());
                flat.put(start + 16, &body.to_le_bytes());
            }
        }
        let footer = flat.finish(footer)?;
        writer
            .write_all(&footer)
            .and_then(|()| writer.write_all(&(footer.len() as u32).to_le_bytes()))
            .and_then(|()| writer.write_all(MAGIC))
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}
