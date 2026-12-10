#![forbid(unsafe_code)]

use std::io;

use super::thrift::*;

pub struct CompactReader<'a> {
    buf: &'a [u8],
    pos: usize,
    depth: usize,
}

impl<'a> CompactReader<'a> {
    #[must_use]
    pub fn new(buf: &'a [u8]) -> Self {
        Self {
            buf,
            pos: 0,
            depth: 0,
        }
    }

    #[must_use]
    pub fn position(&self) -> usize {
        self.pos
    }

    pub(super) fn read_u8(&mut self) -> io::Result<u8> {
        let b = *self.buf.get(self.pos).ok_or_else(|| {
            io::Error::new(io::ErrorKind::UnexpectedEof, "unexpected EOF in thrift")
        })?;
        self.pos += 1;
        Ok(b)
    }

    pub(super) fn read_uvarint(&mut self) -> io::Result<u64> {
        let mut res = 0u64;
        let mut shift = 0u32;
        loop {
            let b = self.read_u8()?;
            if shift == 63 && (b & 0xFE) != 0 {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "thrift varint overflow",
                ));
            }
            res |= u64::from(b & 0x7F) << shift;
            if (b & 0x80) == 0 {
                return Ok(res);
            }
            shift += 7;
        }
    }

    pub(super) fn read_zigzag_i16(&mut self) -> io::Result<i16> {
        let u = self.read_uvarint()?;
        let v = u16::try_from(u)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "thrift i16 overflow"))?;
        Ok(((v >> 1) as i16) ^ -((v & 1) as i16))
    }

    pub(super) fn read_zigzag_i32(&mut self) -> io::Result<i32> {
        let u = self.read_uvarint()?;
        let v = u32::try_from(u)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "thrift i32 overflow"))?;
        Ok(((v >> 1) as i32) ^ -((v & 1) as i32))
    }

    pub(super) fn read_zigzag_i64(&mut self) -> io::Result<i64> {
        let u = self.read_uvarint()?;
        Ok(((u >> 1) as i64) ^ -((u & 1) as i64))
    }

    pub(super) fn read_binary(&mut self) -> io::Result<Vec<u8>> {
        let len_u = self.read_uvarint()?;
        let len = usize::try_from(len_u).map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidData, "thrift binary length overflow")
        })?;
        let end = self
            .pos
            .checked_add(len)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "thrift offset overflow"))?;
        let slice = self.buf.get(self.pos..end).ok_or_else(|| {
            io::Error::new(io::ErrorKind::UnexpectedEof, "truncated thrift binary")
        })?;
        self.pos = end;
        Ok(slice.to_vec())
    }

    pub(super) fn read_string(&mut self) -> io::Result<String> {
        let bytes = self.read_binary()?;
        String::from_utf8(bytes).map_err(|e| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("invalid UTF-8 in thrift string: {e}"),
            )
        })
    }

    pub(super) fn read_field_header(&mut self, last_id: &mut i16) -> io::Result<Option<(i16, u8)>> {
        let byte = self.read_u8()?;
        if byte == CT_STOP {
            return Ok(None);
        }
        let ty = byte & 0x0F;
        let delta = (byte >> 4) & 0x0F;
        let id = if delta == 0 {
            self.read_zigzag_i16()?
        } else {
            last_id.checked_add(i16::from(delta)).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "thrift field id overflow")
            })?
        };
        *last_id = id;
        Ok(Some((id, ty)))
    }

    pub(super) fn read_list_header(&mut self) -> io::Result<(u8, usize)> {
        let byte = self.read_u8()?;
        let elem_ty = byte & 0x0F;
        let size_nib = (byte >> 4) & 0x0F;
        let len = if size_nib == 0x0F {
            usize::try_from(self.read_uvarint()?).map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidData, "thrift list length overflow")
            })?
        } else {
            usize::from(size_nib)
        };
        if len > MAX_THRIFT_LIST_LEN {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "thrift list exceeds safety cap",
            ));
        }
        Ok((elem_ty, len))
    }

    pub(super) fn enter_depth(&mut self) -> io::Result<()> {
        self.depth += 1;
        if self.depth > MAX_THRIFT_DEPTH {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "thrift nesting exceeds maximum depth",
            ));
        }
        Ok(())
    }

    pub(super) fn leave_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    pub(super) fn skip_type(&mut self, ty: u8) -> io::Result<()> {
        match ty {
            CT_TRUE | CT_FALSE => Ok(()),
            CT_BYTE => {
                let _ = self.read_u8()?;
                Ok(())
            }
            CT_I16 | CT_I32 | CT_I64 => {
                let _ = self.read_uvarint()?;
                Ok(())
            }
            CT_DOUBLE => {
                let end = self.pos.checked_add(8).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "thrift offset overflow")
                })?;
                if end > self.buf.len() {
                    return Err(io::Error::new(
                        io::ErrorKind::UnexpectedEof,
                        "truncated thrift double",
                    ));
                }
                self.pos = end;
                Ok(())
            }
            CT_BINARY => {
                let _ = self.read_binary()?;
                Ok(())
            }
            CT_LIST | CT_SET => {
                self.enter_depth()?;
                let (elem_ty, len) = self.read_list_header()?;
                for _ in 0..len {
                    self.skip_type(elem_ty)?;
                }
                self.leave_depth();
                Ok(())
            }
            CT_MAP => {
                self.enter_depth()?;
                let count = usize::try_from(self.read_uvarint()?).map_err(|_| {
                    io::Error::new(io::ErrorKind::InvalidData, "thrift map overflow")
                })?;
                if count > MAX_THRIFT_LIST_LEN {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "thrift map exceeds safety cap",
                    ));
                }
                if count > 0 {
                    let kv_byte = self.read_u8()?;
                    let k_ty = (kv_byte >> 4) & 0x0F;
                    let v_ty = kv_byte & 0x0F;
                    for _ in 0..count {
                        self.skip_type(k_ty)?;
                        self.skip_type(v_ty)?;
                    }
                }
                self.leave_depth();
                Ok(())
            }
            CT_STRUCT => {
                self.enter_depth()?;
                let mut last_id = 0i16;
                while let Some((_, fty)) = self.read_field_header(&mut last_id)? {
                    self.skip_type(fty)?;
                }
                self.leave_depth();
                Ok(())
            }
            other => Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("unknown thrift wire type {other}"),
            )),
        }
    }

    pub(super) fn read_bool_val(ty: u8) -> io::Result<bool> {
        match ty {
            CT_TRUE => Ok(true),
            CT_FALSE => Ok(false),
            _ => Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "expected thrift bool field",
            )),
        }
    }

    pub(super) fn read_statistics(&mut self) -> io::Result<Statistics> {
        self.enter_depth()?;
        let mut st = Statistics::default();
        let mut last_id = 0i16;
        while let Some((id, ty)) = self.read_field_header(&mut last_id)? {
            match (id, ty) {
                (1, CT_BINARY) => st.max = Some(self.read_binary()?),
                (2, CT_BINARY) => st.min = Some(self.read_binary()?),
                (3, CT_I64) => st.null_count = Some(self.read_zigzag_i64()?),
                (4, CT_I64) => st.distinct_count = Some(self.read_zigzag_i64()?),
                (5, CT_BINARY) => st.max_value = Some(self.read_binary()?),
                (6, CT_BINARY) => st.min_value = Some(self.read_binary()?),
                (7, CT_TRUE | CT_FALSE) => st.is_max_value_exact = Some(Self::read_bool_val(ty)?),
                (8, CT_TRUE | CT_FALSE) => st.is_min_value_exact = Some(Self::read_bool_val(ty)?),
                _ => self.skip_type(ty)?,
            }
        }
        self.leave_depth();
        Ok(st)
    }

    pub(super) fn read_time_unit(&mut self) -> io::Result<TimeUnit> {
        self.enter_depth()?;
        let mut unit = None;
        let mut last_id = 0i16;
        while let Some((id, ty)) = self.read_field_header(&mut last_id)? {
            if ty != CT_STRUCT {
                self.skip_type(ty)?;
                continue;
            }
            self.skip_type(ty)?;
            unit = match id {
                1 => Some(TimeUnit::Millis),
                2 => Some(TimeUnit::Micros),
                3 => Some(TimeUnit::Nanos),
                _ => unit,
            };
        }
        self.leave_depth();
        unit.ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing Parquet TimeUnit"))
    }

    pub(super) fn read_logical_type(&mut self) -> io::Result<LogicalType> {
        self.enter_depth()?;
        let mut out: Option<LogicalType> = None;
        let mut last_id = 0i16;
        while let Some((id, ty)) = self.read_field_header(&mut last_id)? {
            if ty != CT_STRUCT {
                self.skip_type(ty)?;
                continue;
            }
            match id {
                1 => {
                    self.skip_type(ty)?;
                    out = Some(LogicalType::String);
                }
                5 => {
                    self.enter_depth()?;
                    let mut scale = None;
                    let mut precision = None;
                    let mut sub_last = 0i16;
                    while let Some((sid, sty)) = self.read_field_header(&mut sub_last)? {
                        match (sid, sty) {
                            (1, CT_I32) => scale = Some(self.read_zigzag_i32()?),
                            (2, CT_I32) => precision = Some(self.read_zigzag_i32()?),
                            _ => self.skip_type(sty)?,
                        }
                    }
                    self.leave_depth();
                    out = Some(LogicalType::Decimal {
                        scale: scale.ok_or_else(|| {
                            io::Error::new(io::ErrorKind::InvalidData, "missing decimal scale")
                        })?,
                        precision: precision.ok_or_else(|| {
                            io::Error::new(io::ErrorKind::InvalidData, "missing decimal precision")
                        })?,
                    });
                }
                6 => {
                    self.skip_type(ty)?;
                    out = Some(LogicalType::Date);
                }
                8 => {
                    self.enter_depth()?;
                    let mut utc = None;
                    let mut unit = None;
                    let mut sub_last = 0i16;
                    while let Some((sid, sty)) = self.read_field_header(&mut sub_last)? {
                        match (sid, sty) {
                            (1, CT_TRUE | CT_FALSE) => utc = Some(Self::read_bool_val(sty)?),
                            (2, CT_STRUCT) => unit = Some(self.read_time_unit()?),
                            _ => self.skip_type(sty)?,
                        }
                    }
                    self.leave_depth();
                    out = Some(LogicalType::Timestamp {
                        is_adjusted_to_utc: utc.unwrap_or(false),
                        unit: unit.ok_or_else(|| {
                            io::Error::new(io::ErrorKind::InvalidData, "missing timestamp unit")
                        })?,
                    });
                }
                10 => {
                    self.enter_depth()?;
                    let mut bit_width = None;
                    let mut is_signed = None;
                    let mut sub_last = 0i16;
                    while let Some((sid, sty)) = self.read_field_header(&mut sub_last)? {
                        match (sid, sty) {
                            (1, CT_BYTE) => bit_width = Some(self.read_u8()? as i8),
                            (2, CT_TRUE | CT_FALSE) => is_signed = Some(Self::read_bool_val(sty)?),
                            _ => self.skip_type(sty)?,
                        }
                    }
                    self.leave_depth();
                    out = Some(LogicalType::Int {
                        bit_width: bit_width.ok_or_else(|| {
                            io::Error::new(io::ErrorKind::InvalidData, "missing int bitWidth")
                        })?,
                        is_signed: is_signed.ok_or_else(|| {
                            io::Error::new(io::ErrorKind::InvalidData, "missing int isSigned")
                        })?,
                    });
                }
                11 => {
                    self.skip_type(ty)?;
                    out = Some(LogicalType::Unknown);
                }
                _ => {
                    self.skip_type(ty)?;
                    out = Some(LogicalType::Other(id));
                }
            }
        }
        self.leave_depth();
        out.ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "empty LogicalType union"))
    }

    pub(super) fn read_schema_element(&mut self) -> io::Result<SchemaElement> {
        self.enter_depth()?;
        let mut el = SchemaElement::default();
        let mut last_id = 0i16;
        while let Some((id, ty)) = self.read_field_header(&mut last_id)? {
            match (id, ty) {
                (1, CT_I32) => {
                    let v = self.read_zigzag_i32()?;
                    el.physical_type = Some(
                        PhysicalType::from_i32(v)
                            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?,
                    );
                }
                (2, CT_I32) => el.type_length = Some(self.read_zigzag_i32()?),
                (3, CT_I32) => {
                    let v = self.read_zigzag_i32()?;
                    el.repetition_type = Some(
                        Repetition::from_i32(v)
                            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?,
                    );
                }
                (4, CT_BINARY) => el.name = self.read_string()?,
                (5, CT_I32) => el.num_children = Some(self.read_zigzag_i32()?),
                (6, CT_I32) => el.converted_type = Some(self.read_zigzag_i32()?),
                (7, CT_I32) => el.scale = Some(self.read_zigzag_i32()?),
                (8, CT_I32) => el.precision = Some(self.read_zigzag_i32()?),
                (9, CT_I32) => el.field_id = Some(self.read_zigzag_i32()?),
                (10, CT_STRUCT) => el.logical_type = Some(self.read_logical_type()?),
                _ => self.skip_type(ty)?,
            }
        }
        self.leave_depth();
        Ok(el)
    }

    pub(super) fn read_key_value(&mut self) -> io::Result<KeyValue> {
        self.enter_depth()?;
        let mut key = None;
        let mut value = None;
        let mut last_id = 0i16;
        while let Some((id, ty)) = self.read_field_header(&mut last_id)? {
            match (id, ty) {
                (1, CT_BINARY) => key = Some(self.read_string()?),
                (2, CT_BINARY) => value = Some(self.read_string()?),
                _ => self.skip_type(ty)?,
            }
        }
        self.leave_depth();
        Ok(KeyValue {
            key: key.ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "KeyValue missing key")
            })?,
            value,
        })
    }
}
