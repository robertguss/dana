#![forbid(unsafe_code)]
use super::TokenKind;

impl TokenKind {
    pub fn is_non_key_name(&self) -> bool {
        matches!(
            self,
            Self::Id(_)
                | Self::Allows
                | Self::AntiJoin
                | Self::Asc
                | Self::Bad
                | Self::Bucket
                | Self::Coarsen
                | Self::Columns
                | Self::Contains
                | Self::Count
                | Self::CountDistinct
                | Self::CountIf
                | Self::Db
                | Self::DbUpsert
                | Self::Declassify
                | Self::DedupeBy
                | Self::Derive
                | Self::Desc
                | Self::Distinct
                | Self::DistinctBy
                | Self::Drop
                | Self::Empty
                | Self::FakeDb
                | Self::FakeFile
                | Self::FakeSecret
                | Self::FileKw
                | Self::GroupBy
                | Self::JoinMany
                | Self::JoinManyToOne
                | Self::JoinOne
                | Self::Lag
                | Self::Lead
                | Self::LeftJoinMany
                | Self::LeftJoinManyToOne
                | Self::LeftJoinOne
                | Self::Limit
                | Self::Lower
                | Self::Mask
                | Self::Max
                | Self::Mean
                | Self::Median
                | Self::Min
                | Self::Mode
                | Self::Names
                | Self::OkKw
                | Self::On
                | Self::OrderBy
                | Self::PartitionBy
                | Self::Percentile
                | Self::PivotLonger
                | Self::PivotWider
                | Self::Private
                | Self::Pseudonymize
                | Self::Rank
                | Self::Reason
                | Self::Redact
                | Self::Rename
                | Self::RollingMean
                | Self::RoundTo
                | Self::RowNumber
                | Self::RunningSum
                | Self::SanitizeFormulas
                | Self::Secret
                | Self::Select
                | Self::SemiJoin
                | Self::Shuffle
                | Self::Sort
                | Self::Stddev
                | Self::Stdout
                | Self::Sum
                | Self::Summarize
                | Self::SuppressSmallCells
                | Self::SuppressSmallGroups
                | Self::ToDecimal
                | Self::Trim
                | Self::Union
                | Self::ValidateToken
                | Self::Values
                | Self::Variance
                | Self::Version
                | Self::Window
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
                Self::Bucket | Self::Coarsen | Self::ValidateToken | Self::ToDecimal
            )
    }
}

pub(crate) fn keyword_token(word: &str) -> Option<TokenKind> {
    use TokenKind::*;
    Some(match word {
        "allows" => Allows,
        "and" => And,
        "anti_join" => AntiJoin,
        "as" => As,
        "asc" => Asc,
        "assert" => Assert,
        "bad" => Bad,
        "Bool" => TyBool,
        "bucket" => Bucket,
        "Bytes" => TyBytes,
        "coarsen" => Coarsen,
        "columns" => Columns,
        "contains" => Contains,
        "count" => Count,
        "count_distinct" => CountDistinct,
        "count_if" => CountIf,
        "Date" => TyDate,
        "db" => Db,
        "db_upsert" => DbUpsert,
        "Decimal" => TyDecimal,
        "declassify" => Declassify,
        "dedupe_by" => DedupeBy,
        "derive" => Derive,
        "desc" => Desc,
        "distinct" => Distinct,
        "distinct_by" => DistinctBy,
        "drop" => Drop,
        "Duration" => TyDuration,
        "else" => Else,
        "empty" => Empty,
        "fake_db" => FakeDb,
        "fake_file" => FakeFile,
        "fake_secret" => FakeSecret,
        "false" => False,
        "file" => FileKw,
        "Float" => TyFloat,
        "fn" => Fn,
        "from" => From,
        "group_by" => GroupBy,
        "if" => If,
        "Int" => TyInt,
        "join_many" => JoinMany,
        "join_many_to_one" => JoinManyToOne,
        "join_one" => JoinOne,
        "key" => Key,
        "lag" => Lag,
        "lead" => Lead,
        "left_join_many" => LeftJoinMany,
        "left_join_many_to_one" => LeftJoinManyToOne,
        "left_join_one" => LeftJoinOne,
        "limit" => Limit,
        "lower" => Lower,
        "mask" => Mask,
        "max" => Max,
        "mean" => Mean,
        "median" => Median,
        "min" => Min,
        "mode" => Mode,
        "names" => Names,
        "none" => NoneKw,
        "not" => Not,
        "ok" => OkKw,
        "on" => On,
        "or" => Or,
        "order_by" => OrderBy,
        "partition_by" => PartitionBy,
        "percentile" => Percentile,
        "pipeline" => Pipeline,
        "pivot_longer" => PivotLonger,
        "pivot_wider" => PivotWider,
        "private" => Private,
        "pseudonymize" => Pseudonymize,
        "rank" => Rank,
        "reason" => Reason,
        "redact" => Redact,
        "rename" => Rename,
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
        "sort" => Sort,
        "source" => Source,
        "stddev" => Stddev,
        "stdout" => Stdout,
        "sum" => Sum,
        "summarize" => Summarize,
        "suppress_small_cells" => SuppressSmallCells,
        "suppress_small_groups" => SuppressSmallGroups,
        "table" => Table,
        "Table" => TableType,
        "tag" => Tag,
        "test" => Test,
        "Text" => TyText,
        "Timestamp" => TyTimestamp,
        "to_decimal" => ToDecimal,
        "trim" => Trim,
        "true" => True,
        "union" => Union,
        "untrusted" => Untrusted,
        "validate_token" => ValidateToken,
        "values" => Values,
        "variance" => Variance,
        "version" => Version,
        "where" => Where,
        "window" => Window,
        _ => return None,
    })
}
