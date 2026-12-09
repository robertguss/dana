#![forbid(unsafe_code)]

use dana_core::ir::{Base, Field, Payload, ScalarTy, Value};
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

pub const DEFAULT_BATCH_SIZE: usize = 2048;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NullBitmap {
    words: Vec<u64>,
    len: usize,
}

impl NullBitmap {
    #[must_use]
    pub fn all_valid(len: usize) -> Self {
        let word_count = len.div_ceil(64);
        let mut words = vec![u64::MAX; word_count];
        let rem = len % 64;
        if rem != 0
            && let Some(last) = words.last_mut()
        {
            *last = (1u64 << rem) - 1;
        }
        Self { words, len }
    }

    #[must_use]
    pub fn is_valid(&self, row: usize) -> bool {
        if row >= self.len {
            return false;
        }
        ((self.words[row / 64] >> (row % 64)) & 1) != 0
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.len
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[must_use]
    pub fn any_null(&self) -> bool {
        let full_words = self.len / 64;
        if self.words[..full_words].iter().any(|&w| w != u64::MAX) {
            return true;
        }
        let rem = self.len % 64;
        if rem != 0 {
            let mask = (1u64 << rem) - 1;
            return (self.words[full_words] & mask) != mask;
        }
        false
    }

    #[must_use]
    pub fn to_bool_vec(&self) -> Vec<bool> {
        (0..self.len).map(|i| self.is_valid(i)).collect()
    }
}

#[derive(Clone, Debug)]
pub struct NullBitmapBuilder {
    words: Vec<u64>,
    len: usize,
    any_null: bool,
}

impl NullBitmapBuilder {
    #[must_use]
    pub fn with_capacity(cap: usize) -> Self {
        Self {
            words: Vec::with_capacity(cap.div_ceil(64)),
            len: 0,
            any_null: false,
        }
    }

    pub fn push(&mut self, valid: bool) {
        let word_idx = self.len / 64;
        let bit_idx = self.len % 64;
        if word_idx == self.words.len() {
            self.words.push(0);
        }
        if valid {
            self.words[word_idx] |= 1u64 << bit_idx;
        } else {
            self.any_null = true;
        }
        self.len += 1;
    }

    #[must_use]
    pub fn finish(self) -> Option<NullBitmap> {
        self.any_null.then_some(NullBitmap {
            words: self.words,
            len: self.len,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ColumnData {
    Int(Vec<i64>),
    Decimal(Vec<i128>),
    Float(Vec<u64>),
    Bool(Vec<u8>),
    Text { offsets: Vec<usize>, data: Vec<u8> },
    Bytes { offsets: Vec<usize>, data: Vec<u8> },
    Date(Vec<i32>),
    Timestamp(Vec<i64>),
    Duration(Vec<i64>),
}

impl ColumnData {
    #[must_use]
    pub fn len(&self) -> usize {
        match self {
            Self::Int(v) | Self::Timestamp(v) | Self::Duration(v) => v.len(),
            Self::Decimal(v) => v.len(),
            Self::Float(v) => v.len(),
            Self::Bool(v) => v.len(),
            Self::Text { offsets, .. } | Self::Bytes { offsets, .. } => {
                offsets.len().saturating_sub(1)
            }
            Self::Date(v) => v.len(),
        }
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[must_use]
    pub fn text_at(&self, row: usize) -> Option<&str> {
        let Self::Text { offsets, data } = self else {
            return None;
        };
        let start = *offsets.get(row)?;
        let end = *offsets.get(row + 1)?;
        std::str::from_utf8(&data[start..end]).ok()
    }

    #[must_use]
    pub fn bytes_at(&self, row: usize) -> Option<&[u8]> {
        let Self::Bytes { offsets, data } = self else {
            return None;
        };
        let start = *offsets.get(row)?;
        let end = *offsets.get(row + 1)?;
        Some(&data[start..end])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Column {
    pub ty: ScalarTy,
    pub data: ColumnData,
    pub validity: Option<NullBitmap>,
}

impl Column {
    #[must_use]
    pub fn empty(ty: ScalarTy) -> Self {
        ColumnBuilder::new(ty, 0).finish()
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.data.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[must_use]
    pub fn is_valid(&self, row: usize) -> bool {
        self.validity.as_ref().is_none_or(|bm| bm.is_valid(row))
    }

    #[must_use]
    pub fn get_payload(&self, row: usize) -> Payload {
        if !self.is_valid(row) {
            return Payload::None;
        }
        match &self.data {
            ColumnData::Int(v) => Payload::Int(v[row]),
            ColumnData::Decimal(v) => Payload::Decimal(v[row]),
            ColumnData::Float(v) => Payload::Float(v[row]),
            ColumnData::Bool(v) => Payload::Bool(v[row] != 0),
            ColumnData::Text { offsets, data } => {
                let s = &data[offsets[row]..offsets[row + 1]];
                Payload::Text(String::from_utf8_lossy(s).into_owned())
            }
            ColumnData::Bytes { offsets, data } => {
                Payload::Bytes(data[offsets[row]..offsets[row + 1]].to_vec())
            }
            ColumnData::Date(v) => Payload::Date(v[row]),
            ColumnData::Timestamp(v) => Payload::Timestamp(v[row]),
            ColumnData::Duration(v) => Payload::Duration(v[row]),
        }
    }

    #[must_use]
    pub fn get_value(&self, row: usize) -> Value {
        Value(self.ty, self.get_payload(row))
    }

    #[must_use]
    pub fn take_indices(&self, indices: &[usize]) -> Self {
        let mut b = ColumnBuilder::new(self.ty, indices.len());
        for &idx in indices {
            if !self.is_valid(idx) {
                b.push_null();
                continue;
            }
            match &self.data {
                ColumnData::Int(v) => b.push_int(v[idx]),
                ColumnData::Decimal(v) => b.push_decimal(v[idx]),
                ColumnData::Float(v) => b.push_float_bits(v[idx]),
                ColumnData::Bool(v) => b.push_bool(v[idx] != 0),
                ColumnData::Text { offsets, data } => {
                    let s = &data[offsets[idx]..offsets[idx + 1]];
                    b.push_text_bytes(s);
                }
                ColumnData::Bytes { offsets, data } => {
                    b.push_bytes(&data[offsets[idx]..offsets[idx + 1]]);
                }
                ColumnData::Date(v) => b.push_date(v[idx]),
                ColumnData::Timestamp(v) => b.push_timestamp(v[idx]),
                ColumnData::Duration(v) => b.push_duration(v[idx]),
            }
        }
        b.finish()
    }

    #[must_use]
    pub fn filter_mask(&self, mask: &[bool]) -> Self {
        let count = mask.iter().filter(|&&m| m).count();
        let mut b = ColumnBuilder::new(self.ty, count);
        for (idx, &keep) in mask.iter().enumerate() {
            if !keep {
                continue;
            }
            if !self.is_valid(idx) {
                b.push_null();
                continue;
            }
            match &self.data {
                ColumnData::Int(v) => b.push_int(v[idx]),
                ColumnData::Decimal(v) => b.push_decimal(v[idx]),
                ColumnData::Float(v) => b.push_float_bits(v[idx]),
                ColumnData::Bool(v) => b.push_bool(v[idx] != 0),
                ColumnData::Text { offsets, data } => {
                    b.push_text_bytes(&data[offsets[idx]..offsets[idx + 1]]);
                }
                ColumnData::Bytes { offsets, data } => {
                    b.push_bytes(&data[offsets[idx]..offsets[idx + 1]]);
                }
                ColumnData::Date(v) => b.push_date(v[idx]),
                ColumnData::Timestamp(v) => b.push_timestamp(v[idx]),
                ColumnData::Duration(v) => b.push_duration(v[idx]),
            }
        }
        b.finish()
    }

    #[must_use]
    pub fn cell_eq(&self, row_a: usize, other: &Self, row_b: usize) -> bool {
        let va = self.is_valid(row_a);
        let vb = other.is_valid(row_b);
        if !va || !vb {
            return va == vb;
        }
        match (&self.data, &other.data) {
            (ColumnData::Int(a), ColumnData::Int(b))
            | (ColumnData::Timestamp(a), ColumnData::Timestamp(b))
            | (ColumnData::Duration(a), ColumnData::Duration(b)) => a[row_a] == b[row_b],
            (ColumnData::Decimal(a), ColumnData::Decimal(b)) => a[row_a] == b[row_b],
            (ColumnData::Float(a), ColumnData::Float(b)) => a[row_a] == b[row_b],
            (ColumnData::Bool(a), ColumnData::Bool(b)) => (a[row_a] != 0) == (b[row_b] != 0),
            (
                ColumnData::Text {
                    offsets: oa,
                    data: da,
                },
                ColumnData::Text {
                    offsets: ob,
                    data: db,
                },
            )
            | (
                ColumnData::Bytes {
                    offsets: oa,
                    data: da,
                },
                ColumnData::Bytes {
                    offsets: ob,
                    data: db,
                },
            ) => da[oa[row_a]..oa[row_a + 1]] == db[ob[row_b]..ob[row_b + 1]],
            (ColumnData::Date(a), ColumnData::Date(b)) => a[row_a] == b[row_b],
            _ => false,
        }
    }

    pub fn hash_cell(&self, row: usize, h: &mut impl Hasher) {
        if !self.is_valid(row) {
            0u8.hash(h);
            return;
        }
        1u8.hash(h);
        match &self.data {
            ColumnData::Int(v) | ColumnData::Timestamp(v) | ColumnData::Duration(v) => {
                v[row].hash(h)
            }
            ColumnData::Decimal(v) => v[row].hash(h),
            ColumnData::Float(v) => v[row].hash(h),
            ColumnData::Bool(v) => (v[row] != 0).hash(h),
            ColumnData::Text { offsets, data } | ColumnData::Bytes { offsets, data } => {
                data[offsets[row]..offsets[row + 1]].hash(h);
            }
            ColumnData::Date(v) => v[row].hash(h),
        }
    }
}

pub struct ColumnBuilder {
    ty: ScalarTy,
    data: ColumnData,
    validity: Option<NullBitmapBuilder>,
}

impl ColumnBuilder {
    #[must_use]
    pub fn new(ty: ScalarTy, cap: usize) -> Self {
        let data = match ty.base {
            Base::Int => ColumnData::Int(Vec::with_capacity(cap)),
            Base::Decimal => ColumnData::Decimal(Vec::with_capacity(cap)),
            Base::Float => ColumnData::Float(Vec::with_capacity(cap)),
            Base::Bool => ColumnData::Bool(Vec::with_capacity(cap)),
            Base::Text => {
                let mut offsets = Vec::with_capacity(cap + 1);
                offsets.push(0);
                ColumnData::Text {
                    offsets,
                    data: Vec::with_capacity(cap.saturating_mul(16)),
                }
            }
            Base::Bytes => {
                let mut offsets = Vec::with_capacity(cap + 1);
                offsets.push(0);
                ColumnData::Bytes {
                    offsets,
                    data: Vec::with_capacity(cap.saturating_mul(16)),
                }
            }
            Base::Date => ColumnData::Date(Vec::with_capacity(cap)),
            Base::Timestamp => ColumnData::Timestamp(Vec::with_capacity(cap)),
            Base::Duration => ColumnData::Duration(Vec::with_capacity(cap)),
        };
        let validity = ty.nullable.then(|| NullBitmapBuilder::with_capacity(cap));
        Self { ty, data, validity }
    }

    pub fn push_null(&mut self) {
        if let Some(bm) = &mut self.validity {
            bm.push(false);
        }
        match &mut self.data {
            ColumnData::Int(v) | ColumnData::Timestamp(v) | ColumnData::Duration(v) => v.push(0),
            ColumnData::Decimal(v) => v.push(0),
            ColumnData::Float(v) => v.push(0),
            ColumnData::Bool(v) => v.push(0),
            ColumnData::Text { offsets, data } | ColumnData::Bytes { offsets, data } => {
                offsets.push(data.len());
            }
            ColumnData::Date(v) => v.push(0),
        }
    }

    pub fn push_int(&mut self, val: i64) {
        if let Some(bm) = &mut self.validity {
            bm.push(true);
        }
        if let ColumnData::Int(v) = &mut self.data {
            v.push(val);
        }
    }

    pub fn push_decimal(&mut self, val: i128) {
        if let Some(bm) = &mut self.validity {
            bm.push(true);
        }
        if let ColumnData::Decimal(v) = &mut self.data {
            v.push(val);
        }
    }

    pub fn push_float_bits(&mut self, bits: u64) {
        if let Some(bm) = &mut self.validity {
            bm.push(true);
        }
        if let ColumnData::Float(v) = &mut self.data {
            v.push(if bits == (1u64 << 63) { 0 } else { bits });
        }
    }

    pub fn push_bool(&mut self, val: bool) {
        if let Some(bm) = &mut self.validity {
            bm.push(true);
        }
        if let ColumnData::Bool(v) = &mut self.data {
            v.push(u8::from(val));
        }
    }

    pub fn push_text(&mut self, val: &str) {
        self.push_text_bytes(val.as_bytes());
    }

    pub fn push_text_bytes(&mut self, bytes: &[u8]) {
        if let Some(bm) = &mut self.validity {
            bm.push(true);
        }
        if let ColumnData::Text { offsets, data } = &mut self.data {
            data.extend_from_slice(bytes);
            offsets.push(data.len());
        }
    }

    pub fn push_bytes(&mut self, bytes: &[u8]) {
        if let Some(bm) = &mut self.validity {
            bm.push(true);
        }
        if let ColumnData::Bytes { offsets, data } = &mut self.data {
            data.extend_from_slice(bytes);
            offsets.push(data.len());
        }
    }

    pub fn push_date(&mut self, val: i32) {
        if let Some(bm) = &mut self.validity {
            bm.push(true);
        }
        if let ColumnData::Date(v) = &mut self.data {
            v.push(val);
        }
    }

    pub fn push_timestamp(&mut self, val: i64) {
        if let Some(bm) = &mut self.validity {
            bm.push(true);
        }
        if let ColumnData::Timestamp(v) = &mut self.data {
            v.push(val);
        }
    }

    pub fn push_duration(&mut self, val: i64) {
        if let Some(bm) = &mut self.validity {
            bm.push(true);
        }
        if let ColumnData::Duration(v) = &mut self.data {
            v.push(val);
        }
    }

    pub fn push_payload(&mut self, p: &Payload) {
        match p {
            Payload::None => self.push_null(),
            Payload::Int(x) => self.push_int(*x),
            Payload::Decimal(x) => self.push_decimal(*x),
            Payload::Float(x) => self.push_float_bits(*x),
            Payload::Bool(x) => self.push_bool(*x),
            Payload::Text(x) => self.push_text(x),
            Payload::Bytes(x) => self.push_bytes(x),
            Payload::Date(x) => self.push_date(*x),
            Payload::Timestamp(x) => self.push_timestamp(*x),
            Payload::Duration(x) => self.push_duration(*x),
        }
    }

    pub fn push_cell_from(&mut self, src: &Column, row: usize) {
        if !src.is_valid(row) {
            self.push_null();
            return;
        }
        match &src.data {
            ColumnData::Int(v) => self.push_int(v[row]),
            ColumnData::Decimal(v) => self.push_decimal(v[row]),
            ColumnData::Float(v) => self.push_float_bits(v[row]),
            ColumnData::Bool(v) => self.push_bool(v[row] != 0),
            ColumnData::Text { offsets, data } => {
                self.push_text_bytes(&data[offsets[row]..offsets[row + 1]]);
            }
            ColumnData::Bytes { offsets, data } => {
                self.push_bytes(&data[offsets[row]..offsets[row + 1]]);
            }
            ColumnData::Date(v) => self.push_date(v[row]),
            ColumnData::Timestamp(v) => self.push_timestamp(v[row]),
            ColumnData::Duration(v) => self.push_duration(v[row]),
        }
    }

    #[must_use]
    pub fn finish(self) -> Column {
        Column {
            ty: self.ty,
            data: self.data,
            validity: self.validity.and_then(NullBitmapBuilder::finish),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnBatch {
    pub cols: Vec<Column>,
    pub len: usize,
}

impl ColumnBatch {
    #[must_use]
    pub fn empty(fields: &[Field]) -> Self {
        Self {
            cols: fields.iter().map(|f| Column::empty(f.ty)).collect(),
            len: 0,
        }
    }

    #[must_use]
    pub fn from_cols(cols: Vec<Column>, len: usize) -> Self {
        Self { cols, len }
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[must_use]
    pub fn row_values(&self, row: usize) -> Vec<Value> {
        self.cols.iter().map(|c| c.get_value(row)).collect()
    }

    #[must_use]
    pub fn to_rows(&self) -> Vec<Vec<Value>> {
        (0..self.len).map(|r| self.row_values(r)).collect()
    }

    #[must_use]
    pub fn from_rows(fields: &[Field], rows: &[Vec<Value>], batch_size: usize) -> Vec<Self> {
        let cap = batch_size.max(1);
        let mut out = Vec::new();
        for chunk in rows.chunks(cap) {
            let mut builders: Vec<ColumnBuilder> = fields
                .iter()
                .map(|f| ColumnBuilder::new(f.ty, chunk.len()))
                .collect();
            for row in chunk {
                for (b, val) in builders.iter_mut().zip(row) {
                    b.push_payload(&val.1);
                }
            }
            let cols = builders.into_iter().map(ColumnBuilder::finish).collect();
            out.push(Self {
                cols,
                len: chunk.len(),
            });
        }
        out
    }

    #[must_use]
    pub fn filter_mask(&self, mask: &[bool]) -> Self {
        let count = mask.iter().filter(|&&m| m).count();
        let cols = self.cols.iter().map(|c| c.filter_mask(mask)).collect();
        Self { cols, len: count }
    }

    #[must_use]
    pub fn take_indices(&self, indices: &[usize]) -> Self {
        let cols = self.cols.iter().map(|c| c.take_indices(indices)).collect();
        Self {
            cols,
            len: indices.len(),
        }
    }

    #[must_use]
    pub fn hash_tuple(&self, row: usize, col_indices: &[usize]) -> u64 {
        let mut hasher = DefaultHasher::new();
        for &ci in col_indices {
            self.cols[ci].hash_cell(row, &mut hasher);
        }
        hasher.finish()
    }

    #[must_use]
    pub fn tuple_eq(
        &self,
        row_a: usize,
        other: &Self,
        row_b: usize,
        col_indices: &[usize],
    ) -> bool {
        col_indices
            .iter()
            .all(|&ci| self.cols[ci].cell_eq(row_a, &other.cols[ci], row_b))
    }
}

#[must_use]
pub fn batches_to_rows(batches: &[ColumnBatch]) -> Vec<Vec<Value>> {
    let total: usize = batches.iter().map(|b| b.len).sum();
    let mut rows = Vec::with_capacity(total);
    for b in batches {
        for r in 0..b.len {
            rows.push(b.row_values(r));
        }
    }
    rows
}

pub struct BatchBuilder {
    tys: Vec<ScalarTy>,
    builders: Vec<ColumnBuilder>,
    len: usize,
    cap: usize,
}

impl BatchBuilder {
    #[must_use]
    pub fn new(tys: Vec<ScalarTy>, cap: usize) -> Self {
        let cap = cap.max(1);
        let builders = tys.iter().map(|&ty| ColumnBuilder::new(ty, cap)).collect();
        Self {
            tys,
            builders,
            len: 0,
            cap,
        }
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.len
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[must_use]
    pub fn is_full(&self) -> bool {
        self.len >= self.cap
    }

    pub fn push_payloads(&mut self, vals: &[Payload]) {
        for (b, p) in self.builders.iter_mut().zip(vals) {
            b.push_payload(p);
        }
        self.len += 1;
    }

    pub fn push_values(&mut self, vals: &[Value]) {
        for (b, v) in self.builders.iter_mut().zip(vals) {
            b.push_payload(&v.1);
        }
        self.len += 1;
    }

    pub fn push_batch_row(&mut self, batch: &ColumnBatch, row: usize) {
        for (b, col) in self.builders.iter_mut().zip(&batch.cols) {
            b.push_cell_from(col, row);
        }
        self.len += 1;
    }

    pub fn push_batch_row_subset(
        &mut self,
        batch: &ColumnBatch,
        row: usize,
        col_indices: &[usize],
    ) {
        for (b, &ci) in self.builders.iter_mut().zip(col_indices) {
            b.push_cell_from(&batch.cols[ci], row);
        }
        self.len += 1;
    }

    #[must_use]
    pub fn flush(&mut self) -> Option<ColumnBatch> {
        if self.len == 0 {
            return None;
        }
        let fresh = self
            .tys
            .iter()
            .map(|&ty| ColumnBuilder::new(ty, self.cap))
            .collect();
        let finished = std::mem::replace(&mut self.builders, fresh);
        let cols = finished.into_iter().map(ColumnBuilder::finish).collect();
        let batch_len = self.len;
        self.len = 0;
        Some(ColumnBatch {
            cols,
            len: batch_len,
        })
    }
}
