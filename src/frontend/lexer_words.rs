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
                | Self::Auth
                | Self::Bad
                | Self::Bearer
                | Self::Bucket
                | Self::Coarsen
                | Self::Columns
                | Self::Contains
                | Self::Count
                | Self::CountDistinct
                | Self::CountIf
                | Self::Cursor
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
                | Self::FakeHttps
                | Self::FakeSecret
                | Self::FileKw
                | Self::GroupBy
                | Self::HasMore
                | Self::Host
                | Self::Https
                | Self::Items
                | Self::JoinMany
                | Self::JoinManyToOne
                | Self::JoinOne
                | Self::Lag
                | Self::Lead
                | Self::LeftJoinMany
                | Self::LeftJoinManyToOne
                | Self::LeftJoinOne
                | Self::Limit
                | Self::LinkHeader
                | Self::Lower
                | Self::Mask
                | Self::Max
                | Self::MaxPages
                | Self::Mean
                | Self::Median
                | Self::Min
                | Self::Mode
                | Self::Names
                | Self::Next
                | Self::OkKw
                | Self::On
                | Self::OrderBy
                | Self::PageNumber
                | Self::Paginate
                | Self::Param
                | Self::PartitionBy
                | Self::Path
                | Self::Percentile
                | Self::PerPage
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
                | Self::Single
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
        "auth" => Auth,
        "bad" => Bad,
        "bearer" => Bearer,
        "Bool" => TyBool,
        "bucket" => Bucket,
        "Bytes" => TyBytes,
        "coarsen" => Coarsen,
        "columns" => Columns,
        "contains" => Contains,
        "count" => Count,
        "count_distinct" => CountDistinct,
        "count_if" => CountIf,
        "cursor" => Cursor,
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
        "fake_https" => FakeHttps,
        "fake_secret" => FakeSecret,
        "false" => False,
        "file" => FileKw,
        "Float" => TyFloat,
        "fn" => Fn,
        "from" => From,
        "group_by" => GroupBy,
        "has_more" => HasMore,
        "host" => Host,
        "https" => Https,
        "if" => If,
        "Int" => TyInt,
        "items" => Items,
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
        "link_header" => LinkHeader,
        "lower" => Lower,
        "mask" => Mask,
        "max" => Max,
        "max_pages" => MaxPages,
        "mean" => Mean,
        "median" => Median,
        "min" => Min,
        "mode" => Mode,
        "names" => Names,
        "next" => Next,
        "none" => NoneKw,
        "not" => Not,
        "ok" => OkKw,
        "on" => On,
        "or" => Or,
        "order_by" => OrderBy,
        "page_number" => PageNumber,
        "paginate" => Paginate,
        "param" => Param,
        "partition_by" => PartitionBy,
        "path" => Path,
        "percentile" => Percentile,
        "per_page" => PerPage,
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
        "single" => Single,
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
