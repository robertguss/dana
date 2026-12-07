#![forbid(unsafe_code)]

use std::io;

use super::thrift::*;
use super::thrift_read::CompactReader;

impl<'a> CompactReader<'a> {
    pub fn read_page_header(&mut self) -> io::Result<PageHeader> {
        self.enter_depth()?;
        let mut page_type = None;
        let mut uncompressed_page_size = None;
        let mut compressed_page_size = None;
        let mut crc = None;
        let mut data_page_header = None;
        let mut dictionary_page_header = None;
        let mut data_page_header_v2 = None;
        let mut last_id = 0i16;
        while let Some((id, ty)) = self.read_field_header(&mut last_id)? {
            match (id, ty) {
                (1, CT_I32) => {
                    let v = self.read_zigzag_i32()?;
                    page_type = Some(
                        PageType::from_i32(v)
                            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?,
                    );
                }
                (2, CT_I32) => uncompressed_page_size = Some(self.read_zigzag_i32()?),
                (3, CT_I32) => compressed_page_size = Some(self.read_zigzag_i32()?),
                (4, CT_I32) => crc = Some(self.read_zigzag_i32()?),
                (5, CT_STRUCT) => data_page_header = Some(self.read_data_page_header()?),
                (7, CT_STRUCT) => {
                    dictionary_page_header = Some(self.read_dictionary_page_header()?)
                }
                (8, CT_STRUCT) => data_page_header_v2 = Some(self.read_data_page_header_v2()?),
                _ => self.skip_type(ty)?,
            }
        }
        self.leave_depth();
        Ok(PageHeader {
            page_type: page_type
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing PageType"))?,
            uncompressed_page_size: uncompressed_page_size.ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "missing uncompressed_page_size")
            })?,
            compressed_page_size: compressed_page_size.ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "missing compressed_page_size")
            })?,
            crc,
            data_page_header,
            dictionary_page_header,
            data_page_header_v2,
        })
    }

    fn read_data_page_header(&mut self) -> io::Result<DataPageHeader> {
        self.enter_depth()?;
        let mut num_values = None;
        let mut encoding = None;
        let mut def_enc = None;
        let mut rep_enc = None;
        let mut statistics = None;
        let mut last_id = 0i16;
        while let Some((id, ty)) = self.read_field_header(&mut last_id)? {
            match (id, ty) {
                (1, CT_I32) => num_values = Some(self.read_zigzag_i32()?),
                (2, CT_I32) => {
                    encoding = Some(
                        Encoding::from_i32(self.read_zigzag_i32()?)
                            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?,
                    );
                }
                (3, CT_I32) => {
                    def_enc = Some(
                        Encoding::from_i32(self.read_zigzag_i32()?)
                            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?,
                    );
                }
                (4, CT_I32) => {
                    rep_enc = Some(
                        Encoding::from_i32(self.read_zigzag_i32()?)
                            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?,
                    );
                }
                (5, CT_STRUCT) => statistics = Some(self.read_statistics()?),
                _ => self.skip_type(ty)?,
            }
        }
        self.leave_depth();
        Ok(DataPageHeader {
            num_values: num_values
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing num_values"))?,
            encoding: encoding
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing encoding"))?,
            definition_level_encoding: def_enc.ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "missing definition_level_encoding",
                )
            })?,
            repetition_level_encoding: rep_enc.ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "missing repetition_level_encoding",
                )
            })?,
            statistics,
        })
    }

    fn read_dictionary_page_header(&mut self) -> io::Result<DictionaryPageHeader> {
        self.enter_depth()?;
        let mut num_values = None;
        let mut encoding = None;
        let mut is_sorted = None;
        let mut last_id = 0i16;
        while let Some((id, ty)) = self.read_field_header(&mut last_id)? {
            match (id, ty) {
                (1, CT_I32) => num_values = Some(self.read_zigzag_i32()?),
                (2, CT_I32) => {
                    encoding = Some(
                        Encoding::from_i32(self.read_zigzag_i32()?)
                            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?,
                    );
                }
                (3, CT_TRUE | CT_FALSE) => is_sorted = Some(Self::read_bool_val(ty)?),
                _ => self.skip_type(ty)?,
            }
        }
        self.leave_depth();
        Ok(DictionaryPageHeader {
            num_values: num_values.ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "missing dict num_values")
            })?,
            encoding: encoding.ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "missing dict encoding")
            })?,
            is_sorted,
        })
    }

    fn read_data_page_header_v2(&mut self) -> io::Result<DataPageHeaderV2> {
        self.enter_depth()?;
        let mut num_values = None;
        let mut num_nulls = None;
        let mut num_rows = None;
        let mut encoding = None;
        let mut def_len = None;
        let mut rep_len = None;
        let mut is_compressed = None;
        let mut statistics = None;
        let mut last_id = 0i16;
        while let Some((id, ty)) = self.read_field_header(&mut last_id)? {
            match (id, ty) {
                (1, CT_I32) => num_values = Some(self.read_zigzag_i32()?),
                (2, CT_I32) => num_nulls = Some(self.read_zigzag_i32()?),
                (3, CT_I32) => num_rows = Some(self.read_zigzag_i32()?),
                (4, CT_I32) => {
                    encoding = Some(
                        Encoding::from_i32(self.read_zigzag_i32()?)
                            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?,
                    );
                }
                (5, CT_I32) => def_len = Some(self.read_zigzag_i32()?),
                (6, CT_I32) => rep_len = Some(self.read_zigzag_i32()?),
                (7, CT_TRUE | CT_FALSE) => is_compressed = Some(Self::read_bool_val(ty)?),
                (8, CT_STRUCT) => statistics = Some(self.read_statistics()?),
                _ => self.skip_type(ty)?,
            }
        }
        self.leave_depth();
        Ok(DataPageHeaderV2 {
            num_values: num_values.ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "missing v2 num_values")
            })?,
            num_nulls: num_nulls.ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "missing v2 num_nulls")
            })?,
            num_rows: num_rows
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing v2 num_rows"))?,
            encoding: encoding
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing v2 encoding"))?,
            definition_levels_byte_length: def_len
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing v2 def_len"))?,
            repetition_levels_byte_length: rep_len
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing v2 rep_len"))?,
            is_compressed,
            statistics,
        })
    }

    fn read_column_metadata(&mut self) -> io::Result<ColumnMetaData> {
        self.enter_depth()?;
        let mut physical_type = None;
        let mut encodings = Vec::new();
        let mut path_in_schema = Vec::new();
        let mut codec = None;
        let mut num_values = None;
        let mut total_uncompressed_size = None;
        let mut total_compressed_size = None;
        let mut key_value_metadata = Vec::new();
        let mut data_page_offset = None;
        let mut index_page_offset = None;
        let mut dictionary_page_offset = None;
        let mut statistics = None;
        let mut last_id = 0i16;
        while let Some((id, ty)) = self.read_field_header(&mut last_id)? {
            match (id, ty) {
                (1, CT_I32) => {
                    physical_type = Some(
                        PhysicalType::from_i32(self.read_zigzag_i32()?)
                            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?,
                    );
                }
                (2, CT_LIST) => {
                    let (elem_ty, len) = self.read_list_header()?;
                    if elem_ty != CT_I32 {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "expected I32 list for encodings",
                        ));
                    }
                    encodings.reserve(len.min(4096));
                    for _ in 0..len {
                        let e = Encoding::from_i32(self.read_zigzag_i32()?)
                            .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err))?;
                        encodings.push(e);
                    }
                }
                (3, CT_LIST) => {
                    let (elem_ty, len) = self.read_list_header()?;
                    if elem_ty != CT_BINARY {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "expected STRING list for path_in_schema",
                        ));
                    }
                    path_in_schema.reserve(len.min(4096));
                    for _ in 0..len {
                        path_in_schema.push(self.read_string()?);
                    }
                }
                (4, CT_I32) => {
                    codec = Some(
                        CompressionCodec::from_i32(self.read_zigzag_i32()?)
                            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?,
                    );
                }
                (5, CT_I64) => num_values = Some(self.read_zigzag_i64()?),
                (6, CT_I64) => total_uncompressed_size = Some(self.read_zigzag_i64()?),
                (7, CT_I64) => total_compressed_size = Some(self.read_zigzag_i64()?),
                (8, CT_LIST) => {
                    let (elem_ty, len) = self.read_list_header()?;
                    if elem_ty != CT_STRUCT {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "expected STRUCT list for key_value_metadata",
                        ));
                    }
                    for _ in 0..len {
                        key_value_metadata.push(self.read_key_value()?);
                    }
                }
                (9, CT_I64) => data_page_offset = Some(self.read_zigzag_i64()?),
                (10, CT_I64) => index_page_offset = Some(self.read_zigzag_i64()?),
                (11, CT_I64) => dictionary_page_offset = Some(self.read_zigzag_i64()?),
                (12, CT_STRUCT) => statistics = Some(self.read_statistics()?),
                _ => self.skip_type(ty)?,
            }
        }
        self.leave_depth();
        Ok(ColumnMetaData {
            physical_type: physical_type.ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "missing ColumnMetaData type")
            })?,
            encodings,
            path_in_schema,
            codec: codec.ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "missing ColumnMetaData codec")
            })?,
            num_values: num_values.ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "missing ColumnMetaData num_values",
                )
            })?,
            total_uncompressed_size: total_uncompressed_size.ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "missing ColumnMetaData total_uncompressed_size",
                )
            })?,
            total_compressed_size: total_compressed_size.ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "missing ColumnMetaData total_compressed_size",
                )
            })?,
            key_value_metadata,
            data_page_offset: data_page_offset.ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "missing ColumnMetaData data_page_offset",
                )
            })?,
            index_page_offset,
            dictionary_page_offset,
            statistics,
        })
    }

    fn read_column_chunk(&mut self) -> io::Result<ColumnChunk> {
        self.enter_depth()?;
        let mut file_path = None;
        let mut file_offset = None;
        let mut meta_data = None;
        let mut last_id = 0i16;
        while let Some((id, ty)) = self.read_field_header(&mut last_id)? {
            match (id, ty) {
                (1, CT_BINARY) => file_path = Some(self.read_string()?),
                (2, CT_I64) => file_offset = Some(self.read_zigzag_i64()?),
                (3, CT_STRUCT) => meta_data = Some(self.read_column_metadata()?),
                _ => self.skip_type(ty)?,
            }
        }
        self.leave_depth();
        Ok(ColumnChunk {
            file_path,
            file_offset: file_offset.ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "missing ColumnChunk file_offset",
                )
            })?,
            meta_data,
        })
    }

    fn read_row_group(&mut self) -> io::Result<RowGroup> {
        self.enter_depth()?;
        let mut columns = Vec::new();
        let mut total_byte_size = None;
        let mut num_rows = None;
        let mut file_offset = None;
        let mut total_compressed_size = None;
        let mut ordinal = None;
        let mut last_id = 0i16;
        while let Some((id, ty)) = self.read_field_header(&mut last_id)? {
            match (id, ty) {
                (1, CT_LIST) => {
                    let (elem_ty, len) = self.read_list_header()?;
                    if elem_ty != CT_STRUCT {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "expected STRUCT list for RowGroup columns",
                        ));
                    }
                    columns.reserve(len.min(4096));
                    for _ in 0..len {
                        columns.push(self.read_column_chunk()?);
                    }
                }
                (2, CT_I64) => total_byte_size = Some(self.read_zigzag_i64()?),
                (3, CT_I64) => num_rows = Some(self.read_zigzag_i64()?),
                (5, CT_I64) => file_offset = Some(self.read_zigzag_i64()?),
                (6, CT_I64) => total_compressed_size = Some(self.read_zigzag_i64()?),
                (7, CT_I16) => ordinal = Some(self.read_zigzag_i16()?),
                _ => self.skip_type(ty)?,
            }
        }
        self.leave_depth();
        Ok(RowGroup {
            columns,
            total_byte_size: total_byte_size.ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "missing RowGroup total_byte_size",
                )
            })?,
            num_rows: num_rows.ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "missing RowGroup num_rows")
            })?,
            file_offset,
            total_compressed_size,
            ordinal,
        })
    }

    pub fn read_file_metadata(&mut self) -> io::Result<FileMetaData> {
        self.enter_depth()?;
        let mut version = None;
        let mut schema = Vec::new();
        let mut num_rows = None;
        let mut row_groups = Vec::new();
        let mut key_value_metadata = Vec::new();
        let mut created_by = None;
        let mut column_orders_valid: Option<bool> = None;
        let mut column_orders_len = 0usize;
        let mut last_id = 0i16;
        while let Some((id, ty)) = self.read_field_header(&mut last_id)? {
            match (id, ty) {
                (1, CT_I32) => version = Some(self.read_zigzag_i32()?),
                (2, CT_LIST) => {
                    let (elem_ty, len) = self.read_list_header()?;
                    if elem_ty != CT_STRUCT {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "expected STRUCT list for schema",
                        ));
                    }
                    schema.reserve(len.min(4096));
                    for _ in 0..len {
                        schema.push(self.read_schema_element()?);
                    }
                }
                (3, CT_I64) => num_rows = Some(self.read_zigzag_i64()?),
                (4, CT_LIST) => {
                    let (elem_ty, len) = self.read_list_header()?;
                    if elem_ty != CT_STRUCT {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "expected STRUCT list for row_groups",
                        ));
                    }
                    row_groups.reserve(len.min(4096));
                    for _ in 0..len {
                        row_groups.push(self.read_row_group()?);
                    }
                }
                (5, CT_LIST) => {
                    let (elem_ty, len) = self.read_list_header()?;
                    if elem_ty != CT_STRUCT {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "expected STRUCT list for key_value_metadata",
                        ));
                    }
                    key_value_metadata.reserve(len.min(4096));
                    for _ in 0..len {
                        key_value_metadata.push(self.read_key_value()?);
                    }
                }
                (6, CT_BINARY) => created_by = Some(self.read_string()?),
                (7, CT_LIST) => {
                    let (elem_ty, len) = self.read_list_header()?;
                    if elem_ty != CT_STRUCT {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "expected STRUCT list for column_orders",
                        ));
                    }
                    column_orders_len = len;
                    let mut all_type_order = len > 0;
                    for _ in 0..len {
                        self.enter_depth()?;
                        let mut sub_last = 0i16;
                        let mut count_fields = 0usize;
                        let mut saw_type_order = false;
                        while let Some((sid, sty)) = self.read_field_header(&mut sub_last)? {
                            count_fields += 1;
                            if sid == 1 && sty == CT_STRUCT {
                                saw_type_order = true;
                            }
                            self.skip_type(sty)?;
                        }
                        if count_fields != 1 || !saw_type_order {
                            all_type_order = false;
                        }
                        self.leave_depth();
                    }
                    column_orders_valid = Some(all_type_order);
                }
                _ => self.skip_type(ty)?,
            }
        }
        self.leave_depth();
        let has_type_defined_column_orders = match column_orders_valid {
            Some(valid) => valid && column_orders_len == schema.len().saturating_sub(1),
            None => false,
        };
        Ok(FileMetaData {
            version: version.ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "missing FileMetaData version")
            })?,
            schema,
            num_rows: num_rows.ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "missing FileMetaData num_rows")
            })?,
            row_groups,
            key_value_metadata,
            created_by,
            has_type_defined_column_orders,
        })
    }
}
