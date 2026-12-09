#![forbid(unsafe_code)]

use super::thrift::*;

pub struct CompactWriter {
    buf: Vec<u8>,
    id_stack: Vec<i16>,
    last_id: i16,
}

impl Default for CompactWriter {
    fn default() -> Self {
        Self::new()
    }
}

impl CompactWriter {
    #[must_use]
    pub fn new() -> Self {
        Self {
            buf: Vec::with_capacity(256),
            id_stack: Vec::new(),
            last_id: 0,
        }
    }

    #[must_use]
    pub fn into_bytes(self) -> Vec<u8> {
        self.buf
    }

    fn write_uvarint(&mut self, mut n: u64) {
        while n >= 0x80 {
            self.buf.push(((n as u8) & 0x7F) | 0x80);
            n >>= 7;
        }
        self.buf.push(n as u8);
    }

    fn write_zigzag_i16(&mut self, n: i16) {
        let zz = ((n as u16) << 1) ^ ((n >> 15) as u16);
        self.write_uvarint(u64::from(zz));
    }

    fn write_zigzag_i32(&mut self, n: i32) {
        let zz = ((n as u32) << 1) ^ ((n >> 31) as u32);
        self.write_uvarint(u64::from(zz));
    }

    fn write_zigzag_i64(&mut self, n: i64) {
        let zz = ((n as u64) << 1) ^ ((n >> 63) as u64);
        self.write_uvarint(zz);
    }

    fn begin_struct(&mut self) {
        self.id_stack.push(self.last_id);
        self.last_id = 0;
    }

    fn end_struct(&mut self) {
        self.buf.push(CT_STOP);
        self.last_id = self.id_stack.pop().unwrap_or(0);
    }

    fn write_field_header(&mut self, id: i16, ty: u8) {
        let delta = id - self.last_id;
        if (1..=15).contains(&delta) {
            self.buf.push(((delta as u8) << 4) | ty);
        } else {
            self.buf.push(ty);
            self.write_zigzag_i16(id);
        }
        self.last_id = id;
    }

    fn write_bool_field(&mut self, id: i16, val: bool) {
        self.write_field_header(id, if val { CT_TRUE } else { CT_FALSE });
    }

    fn write_byte_field(&mut self, id: i16, val: i8) {
        self.write_field_header(id, CT_BYTE);
        self.buf.push(val as u8);
    }

    fn write_i16_field(&mut self, id: i16, val: i16) {
        self.write_field_header(id, CT_I16);
        self.write_zigzag_i16(val);
    }

    fn write_i32_field(&mut self, id: i16, val: i32) {
        self.write_field_header(id, CT_I32);
        self.write_zigzag_i32(val);
    }

    fn write_i64_field(&mut self, id: i16, val: i64) {
        self.write_field_header(id, CT_I64);
        self.write_zigzag_i64(val);
    }

    fn write_binary_bytes(&mut self, bytes: &[u8]) {
        self.write_uvarint(bytes.len() as u64);
        self.buf.extend_from_slice(bytes);
    }

    fn write_binary_field(&mut self, id: i16, bytes: &[u8]) {
        self.write_field_header(id, CT_BINARY);
        self.write_binary_bytes(bytes);
    }

    fn write_str_field(&mut self, id: i16, s: &str) {
        self.write_binary_field(id, s.as_bytes());
    }

    fn write_list_header(&mut self, id: i16, elem_ty: u8, len: usize) {
        self.write_field_header(id, CT_LIST);
        if len < 15 {
            self.buf.push(((len as u8) << 4) | elem_ty);
        } else {
            self.buf.push(0xF0 | elem_ty);
            self.write_uvarint(len as u64);
        }
    }

    fn write_statistics(&mut self, id: i16, stats: &Statistics) {
        self.write_field_header(id, CT_STRUCT);
        self.begin_struct();
        if let Some(n) = stats.null_count {
            self.write_i64_field(3, n);
        }
        if let Some(mx) = &stats.max_value {
            self.write_binary_field(5, mx);
        }
        if let Some(mn) = &stats.min_value {
            self.write_binary_field(6, mn);
        }
        if let Some(exact) = stats.is_max_value_exact {
            self.write_bool_field(7, exact);
        }
        if let Some(exact) = stats.is_min_value_exact {
            self.write_bool_field(8, exact);
        }
        self.end_struct();
    }

    fn write_logical_type(&mut self, id: i16, lt: &LogicalType) {
        self.write_field_header(id, CT_STRUCT);
        self.begin_struct();
        match lt {
            LogicalType::String => {
                self.write_field_header(1, CT_STRUCT);
                self.begin_struct();
                self.end_struct();
            }
            LogicalType::Decimal { scale, precision } => {
                self.write_field_header(5, CT_STRUCT);
                self.begin_struct();
                self.write_i32_field(1, *scale);
                self.write_i32_field(2, *precision);
                self.end_struct();
            }
            LogicalType::Date => {
                self.write_field_header(6, CT_STRUCT);
                self.begin_struct();
                self.end_struct();
            }
            LogicalType::Timestamp {
                is_adjusted_to_utc,
                unit,
            } => {
                self.write_field_header(8, CT_STRUCT);
                self.begin_struct();
                self.write_bool_field(1, *is_adjusted_to_utc);
                self.write_field_header(2, CT_STRUCT);
                self.begin_struct();
                let unit_id = match unit {
                    TimeUnit::Millis => 1,
                    TimeUnit::Micros => 2,
                    TimeUnit::Nanos => 3,
                };
                self.write_field_header(unit_id, CT_STRUCT);
                self.begin_struct();
                self.end_struct();
                self.end_struct();
                self.end_struct();
            }
            LogicalType::Int {
                bit_width,
                is_signed,
            } => {
                self.write_field_header(10, CT_STRUCT);
                self.begin_struct();
                self.write_byte_field(1, *bit_width);
                self.write_bool_field(2, *is_signed);
                self.end_struct();
            }
            LogicalType::Unknown | LogicalType::Other(_) => {}
        }
        self.end_struct();
    }

    fn write_schema_element(&mut self, el: &SchemaElement) {
        self.begin_struct();
        if let Some(t) = el.physical_type {
            self.write_i32_field(1, t as i32);
        }
        if let Some(tl) = el.type_length {
            self.write_i32_field(2, tl);
        }
        if let Some(r) = el.repetition_type {
            self.write_i32_field(3, r as i32);
        }
        self.write_str_field(4, &el.name);
        if let Some(nc) = el.num_children {
            self.write_i32_field(5, nc);
        }
        if let Some(ct) = el.converted_type {
            self.write_i32_field(6, ct);
        }
        if let Some(sc) = el.scale {
            self.write_i32_field(7, sc);
        }
        if let Some(pr) = el.precision {
            self.write_i32_field(8, pr);
        }
        if let Some(lt) = &el.logical_type {
            self.write_logical_type(10, lt);
        }
        self.end_struct();
    }

    fn write_key_value(&mut self, kv: &KeyValue) {
        self.begin_struct();
        self.write_str_field(1, &kv.key);
        if let Some(v) = &kv.value {
            self.write_str_field(2, v);
        }
        self.end_struct();
    }

    pub fn write_page_header(&mut self, ph: &PageHeader) {
        self.begin_struct();
        self.write_i32_field(1, ph.page_type as i32);
        self.write_i32_field(2, ph.uncompressed_page_size);
        self.write_i32_field(3, ph.compressed_page_size);
        if let Some(crc) = ph.crc {
            self.write_i32_field(4, crc);
        }
        if let Some(dph) = &ph.data_page_header {
            self.write_field_header(5, CT_STRUCT);
            self.begin_struct();
            self.write_i32_field(1, dph.num_values);
            self.write_i32_field(2, dph.encoding as i32);
            self.write_i32_field(3, dph.definition_level_encoding as i32);
            self.write_i32_field(4, dph.repetition_level_encoding as i32);
            if let Some(st) = &dph.statistics {
                self.write_statistics(5, st);
            }
            self.end_struct();
        }
        if let Some(dict) = &ph.dictionary_page_header {
            self.write_field_header(7, CT_STRUCT);
            self.begin_struct();
            self.write_i32_field(1, dict.num_values);
            self.write_i32_field(2, dict.encoding as i32);
            if let Some(sorted) = dict.is_sorted {
                self.write_bool_field(3, sorted);
            }
            self.end_struct();
        }
        if let Some(v2) = &ph.data_page_header_v2 {
            self.write_field_header(8, CT_STRUCT);
            self.begin_struct();
            self.write_i32_field(1, v2.num_values);
            self.write_i32_field(2, v2.num_nulls);
            self.write_i32_field(3, v2.num_rows);
            self.write_i32_field(4, v2.encoding as i32);
            self.write_i32_field(5, v2.definition_levels_byte_length);
            self.write_i32_field(6, v2.repetition_levels_byte_length);
            if let Some(comp) = v2.is_compressed {
                self.write_bool_field(7, comp);
            }
            if let Some(st) = &v2.statistics {
                self.write_statistics(8, st);
            }
            self.end_struct();
        }
        self.end_struct();
    }

    pub fn write_file_metadata(&mut self, meta: &FileMetaData) {
        self.begin_struct();
        self.write_i32_field(1, meta.version);
        self.write_list_header(2, CT_STRUCT, meta.schema.len());
        for el in &meta.schema {
            self.write_schema_element(el);
        }
        self.write_i64_field(3, meta.num_rows);
        self.write_list_header(4, CT_STRUCT, meta.row_groups.len());
        for rg in &meta.row_groups {
            self.begin_struct();
            self.write_list_header(1, CT_STRUCT, rg.columns.len());
            for cc in &rg.columns {
                self.begin_struct();
                if let Some(fp) = &cc.file_path {
                    self.write_str_field(1, fp);
                }
                self.write_i64_field(2, cc.file_offset);
                if let Some(cm) = &cc.meta_data {
                    self.write_field_header(3, CT_STRUCT);
                    self.begin_struct();
                    self.write_i32_field(1, cm.physical_type as i32);
                    self.write_list_header(2, CT_I32, cm.encodings.len());
                    for &enc in &cm.encodings {
                        self.write_zigzag_i32(enc as i32);
                    }
                    self.write_list_header(3, CT_BINARY, cm.path_in_schema.len());
                    for p in &cm.path_in_schema {
                        self.write_binary_bytes(p.as_bytes());
                    }
                    self.write_i32_field(4, cm.codec as i32);
                    self.write_i64_field(5, cm.num_values);
                    self.write_i64_field(6, cm.total_uncompressed_size);
                    self.write_i64_field(7, cm.total_compressed_size);
                    if !cm.key_value_metadata.is_empty() {
                        self.write_list_header(8, CT_STRUCT, cm.key_value_metadata.len());
                        for kv in &cm.key_value_metadata {
                            self.write_key_value(kv);
                        }
                    }
                    self.write_i64_field(9, cm.data_page_offset);
                    if let Some(idx_off) = cm.index_page_offset {
                        self.write_i64_field(10, idx_off);
                    }
                    if let Some(dict_off) = cm.dictionary_page_offset {
                        self.write_i64_field(11, dict_off);
                    }
                    if let Some(st) = &cm.statistics {
                        self.write_statistics(12, st);
                    }
                    self.end_struct();
                }
                self.end_struct();
            }
            self.write_i64_field(2, rg.total_byte_size);
            self.write_i64_field(3, rg.num_rows);
            if let Some(fo) = rg.file_offset {
                self.write_i64_field(5, fo);
            }
            if let Some(tc) = rg.total_compressed_size {
                self.write_i64_field(6, tc);
            }
            if let Some(ord) = rg.ordinal {
                self.write_i16_field(7, ord);
            }
            self.end_struct();
        }
        if !meta.key_value_metadata.is_empty() {
            self.write_list_header(5, CT_STRUCT, meta.key_value_metadata.len());
            for kv in &meta.key_value_metadata {
                self.write_key_value(kv);
            }
        }
        if let Some(cb) = &meta.created_by {
            self.write_str_field(6, cb);
        }
        if meta.has_type_defined_column_orders {
            let leaf_count = meta
                .schema
                .iter()
                .filter(|s| s.physical_type.is_some())
                .count();
            self.write_list_header(7, CT_STRUCT, leaf_count);
            for _ in 0..leaf_count {
                self.begin_struct();
                self.write_field_header(1, CT_STRUCT);
                self.begin_struct();
                self.end_struct();
                self.end_struct();
            }
        }
        self.end_struct();
    }
}
