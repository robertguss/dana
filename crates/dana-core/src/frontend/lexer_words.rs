#![forbid(unsafe_code)]
use super::TokenKind;

impl TokenKind {
    pub fn is_non_key_name(&self) -> bool {
        self.is_non_key_name_a_m() || self.is_non_key_name_n_z()
    }

    fn is_non_key_name_a_m(&self) -> bool {
        matches!(
            self,
            Self::Id(_)
                | Self::Abs
                | Self::Allows
                | Self::AntiJoin
                | Self::Asc
                | Self::Bad
                | Self::Bucket
                | Self::Ceil
                | Self::Coarsen
                | Self::Columns
                | Self::Contains
                | Self::Count
                | Self::CountDistinct
                | Self::CountIf
                | Self::DatePart
                | Self::Day
                | Self::Db
                | Self::DbUpsert
                | Self::Declassify
                | Self::DedupeBy
                | Self::Derive
                | Self::Desc
                | Self::Distinct
                | Self::DistinctBy
                | Self::Dow
                | Self::Drop
                | Self::Empty
                | Self::EndsWith
                | Self::ExtraColumns
                | Self::FakeDb
                | Self::FakeFile
                | Self::FakeSecret
                | Self::FileKw
                | Self::Floor
                | Self::GroupBy
                | Self::Hour
                | Self::Ignore
                | Self::JoinMany
                | Self::JoinManyToOne
                | Self::JoinOne
                | Self::Lag
                | Self::Lead
                | Self::LeftJoinMany
                | Self::LeftJoinManyToOne
                | Self::LeftJoinOne
                | Self::Len
                | Self::Limit
                | Self::Lower
                | Self::Mask
                | Self::Max
                | Self::Mean
                | Self::Median
                | Self::Min
                | Self::Mode
                | Self::Month
        )
    }

    fn is_non_key_name_n_z(&self) -> bool {
        matches!(
            self,
            Self::Names
                | Self::OkKw
                | Self::On
                | Self::OrderBy
                | Self::PartitionBy
                | Self::Percentile
                | Self::PivotLonger
                | Self::PivotWider
                | Self::Private
                | Self::Pseudonymize
                | Self::Quarantine
                | Self::Rank
                | Self::Reason
                | Self::Redact
                | Self::Reject
                | Self::Rename
                | Self::Replace
                | Self::RollingMean
                | Self::RoundTo
                | Self::RowNumber
                | Self::RunningSum
                | Self::SanitizeFormulas
                | Self::Secret
                | Self::Select
                | Self::SemiJoin
                | Self::Shuffle
                | Self::Slice
                | Self::Sort
                | Self::Split
                | Self::StartsWith
                | Self::Stddev
                | Self::Stdout
                | Self::Sum
                | Self::Summarize
                | Self::SuppressSmallCells
                | Self::SuppressSmallGroups
                | Self::ToDecimal
                | Self::ToFloat
                | Self::ToInt
                | Self::Trim
                | Self::TryParseBool
                | Self::TryParseDate
                | Self::TryParseDecimal
                | Self::TryParseFloat
                | Self::TryParseInt
                | Self::TryParseTimestamp
                | Self::Union
                | Self::Upper
                | Self::ValidatePattern
                | Self::ValidateToken
                | Self::Values
                | Self::Variance
                | Self::Version
                | Self::Window
                | Self::Year
        )
    }

    pub fn is_conf_name(&self) -> bool {
        self.is_non_key_name() || matches!(self, Self::Key)
    }

    pub fn is_name(&self) -> bool {
        self.is_conf_name() || matches!(self, Self::Untrusted)
    }

    pub fn is_field_no_key_name(&self) -> bool {
        self.is_non_key_name() || matches!(self, Self::Untrusted)
    }

    pub fn is_var_name(&self) -> bool {
        self.is_name()
            && !matches!(
                self,
                Self::Bucket
                    | Self::Coarsen
                    | Self::ValidatePattern
                    | Self::ValidateToken
                    | Self::ToDecimal
                    | Self::ToFloat
                    | Self::ToInt
                    | Self::TryParseBool
                    | Self::TryParseDate
                    | Self::TryParseDecimal
                    | Self::TryParseFloat
                    | Self::TryParseInt
                    | Self::TryParseTimestamp
            )
    }
}

pub(crate) fn keyword_token(word: &str) -> Option<TokenKind> {
    match word.as_bytes().first().copied()? {
        b'A'..=b'Z' => keyword_token_upper(word),
        b'a'..=b'm' => keyword_token_a_m(word),
        b'n'..=b'z' => keyword_token_n_z(word),
        _ => None,
    }
}

fn keyword_token_upper(word: &str) -> Option<TokenKind> {
    use TokenKind::*;
    Some(match word {
        "Bool" => TyBool,
        "Bytes" => TyBytes,
        "Date" => TyDate,
        "Decimal" => TyDecimal,
        "Duration" => TyDuration,
        "Float" => TyFloat,
        "Int" => TyInt,
        "Table" => TableType,
        "Text" => TyText,
        "Timestamp" => TyTimestamp,
        _ => return None,
    })
}

fn keyword_token_a_m(word: &str) -> Option<TokenKind> {
    use TokenKind::*;
    Some(match word {
        "abs" => Abs,
        "allows" => Allows,
        "and" => And,
        "anti_join" => AntiJoin,
        "as" => As,
        "asc" => Asc,
        "assert" => Assert,
        "bad" => Bad,
        "bucket" => Bucket,
        "ceil" => Ceil,
        "coarsen" => Coarsen,
        "columns" => Columns,
        "contains" => Contains,
        "count" => Count,
        "count_distinct" => CountDistinct,
        "count_if" => CountIf,
        "date" => DatePart,
        "day" => Day,
        "db" => Db,
        "db_upsert" => DbUpsert,
        "declassify" => Declassify,
        "dedupe_by" => DedupeBy,
        "derive" => Derive,
        "desc" => Desc,
        "distinct" => Distinct,
        "distinct_by" => DistinctBy,
        "dow" => Dow,
        "drop" => Drop,
        "else" => Else,
        "empty" => Empty,
        "ends_with" => EndsWith,
        "extra_columns" => ExtraColumns,
        "fake_db" => FakeDb,
        "fake_file" => FakeFile,
        "fake_secret" => FakeSecret,
        "false" => False,
        "file" => FileKw,
        "floor" => Floor,
        "fn" => Fn,
        "from" => From,
        "group_by" => GroupBy,
        "hour" => Hour,
        "if" => If,
        "ignore" => Ignore,
        "import" => Import,
        "in" => In,
        "join_many" => JoinMany,
        "join_many_to_one" => JoinManyToOne,
        "join_one" => JoinOne,
        "key" => Key,
        "lag" => Lag,
        "lead" => Lead,
        "left_join_many" => LeftJoinMany,
        "left_join_many_to_one" => LeftJoinManyToOne,
        "left_join_one" => LeftJoinOne,
        "len" => Len,
        "let" => Let,
        "limit" => Limit,
        "lower" => Lower,
        "mask" => Mask,
        "max" => Max,
        "mean" => Mean,
        "median" => Median,
        "min" => Min,
        "mode" => Mode,
        "month" => Month,
        _ => return None,
    })
}

fn keyword_token_n_z(word: &str) -> Option<TokenKind> {
    use TokenKind::*;
    Some(match word {
        "names" => Names,
        "none" => NoneKw,
        "not" => Not,
        "ok" => OkKw,
        "on" => On,
        "or" => Or,
        "order_by" => OrderBy,
        "param" => Param,
        "partition_by" => PartitionBy,
        "percentile" => Percentile,
        "pipeline" => Pipeline,
        "pivot_longer" => PivotLonger,
        "pivot_wider" => PivotWider,
        "private" => Private,
        "pseudonymize" => Pseudonymize,
        "quarantine" => Quarantine,
        "rank" => Rank,
        "reason" => Reason,
        "redact" => Redact,
        "reject" => Reject,
        "rename" => Rename,
        "replace" => Replace,
        "rolling_mean" => RollingMean,
        "round_to" => RoundTo,
        "row_number" => RowNumber,
        "running_sum" => RunningSum,
        "sanitize_formulas" => SanitizeFormulas,
        "schema" => Schema,
        "secret" => Secret,
        "select" => Select,
        "semi_join" => SemiJoin,
        "shuffle" => Shuffle,
        "sink" => Sink,
        "slice" => Slice,
        "sort" => Sort,
        "source" => Source,
        "split" => Split,
        "starts_with" => StartsWith,
        "stddev" => Stddev,
        "stdout" => Stdout,
        "sum" => Sum,
        "summarize" => Summarize,
        "suppress_small_cells" => SuppressSmallCells,
        "suppress_small_groups" => SuppressSmallGroups,
        "table" => Table,
        "tag" => Tag,
        "test" => Test,
        "to_decimal" => ToDecimal,
        "to_float" => ToFloat,
        "to_int" => ToInt,
        "trim" => Trim,
        "true" => True,
        "try_parse_bool" => TryParseBool,
        "try_parse_date" => TryParseDate,
        "try_parse_decimal" => TryParseDecimal,
        "try_parse_float" => TryParseFloat,
        "try_parse_int" => TryParseInt,
        "try_parse_timestamp" => TryParseTimestamp,
        "union" => Union,
        "untrusted" => Untrusted,
        "upper" => Upper,
        "validate_pattern" => ValidatePattern,
        "validate_token" => ValidateToken,
        "values" => Values,
        "variance" => Variance,
        "version" => Version,
        "where" => Where,
        "window" => Window,
        "year" => Year,
        _ => return None,
    })
}
