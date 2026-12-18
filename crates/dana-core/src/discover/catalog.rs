#![forbid(unsafe_code)]

use super::{base_type_name, string_array, trust_name};
use crate::frontend::json::Json;
use crate::host::lock::{ColLock, DbEngine, EntryLock, NativeType, SchemaLock};
use crate::host::lock_fmt::native_type_spelling;
use crate::host::policy::Policy;
use crate::ir::Target;
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CatalogKind {
    Db,
    File,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CatalogFilter {
    pub kind: Option<CatalogKind>,
    pub database: Option<String>,
    pub name: Option<String>,
}

#[must_use]
pub fn entry_tags_within_grant(entry: &EntryLock, allowed: &BTreeSet<String>) -> bool {
    entry.row.iter().all(|t| allowed.contains(t))
        && entry.order.iter().all(|t| allowed.contains(t))
        && entry
            .columns
            .iter()
            .all(|c| c.tags.iter().all(|t| allowed.contains(t)))
}

#[must_use]
pub fn lock_catalog(policy: &Policy, lock: Option<&SchemaLock>, filter: &CatalogFilter) -> Json {
    let mut entries = Vec::new();

    if let Some(schema_lock) = lock {
        if filter.kind != Some(CatalogKind::File) {
            for (db_name, section) in &schema_lock.databases {
                if let Some(req_db) = &filter.database
                    && req_db != db_name
                {
                    continue;
                }
                for (tbl_name, entry) in &section.tables {
                    if let Some(req_name) = &filter.name
                        && req_name != tbl_name
                    {
                        continue;
                    }
                    let target = Target::Db(db_name.clone(), tbl_name.clone());
                    let access = authorized_access(policy, &target, entry);
                    if access.is_empty() {
                        continue;
                    }
                    let engine_str = match section.engine {
                        DbEngine::Postgres => "postgres",
                        DbEngine::Sqlite => "sqlite",
                    };
                    entries.push(Json::Object(vec![
                        ("kind".into(), Json::String("db".into())),
                        ("database".into(), Json::String(db_name.clone())),
                        ("engine".into(), Json::String(engine_str.into())),
                        ("name".into(), Json::String(tbl_name.clone())),
                        ("access".into(), access_array(&access)),
                        ("row_tags".into(), string_array(&entry.row)),
                        (
                            "row_trust".into(),
                            Json::String(trust_name(entry.row_trust).into()),
                        ),
                        ("order_tags".into(), string_array(&entry.order)),
                        (
                            "order_trust".into(),
                            Json::String(trust_name(entry.order_trust).into()),
                        ),
                        ("keys".into(), keys_json(&entry.keys)),
                        (
                            "columns".into(),
                            Json::Array(
                                entry
                                    .columns
                                    .iter()
                                    .map(|c| col_json(c, Some(section.engine)))
                                    .collect(),
                            ),
                        ),
                    ]));
                }
            }
        }

        if filter.kind != Some(CatalogKind::Db) && filter.database.is_none() {
            for (path, entry) in &schema_lock.files {
                if let Some(req_name) = &filter.name
                    && req_name != path
                {
                    continue;
                }
                let target = Target::File(path.clone());
                let access = authorized_access(policy, &target, entry);
                if access.is_empty() {
                    continue;
                }
                entries.push(Json::Object(vec![
                    ("kind".into(), Json::String("file".into())),
                    ("name".into(), Json::String(path.clone())),
                    ("access".into(), access_array(&access)),
                    ("row_tags".into(), string_array(&entry.row)),
                    (
                        "row_trust".into(),
                        Json::String(trust_name(entry.row_trust).into()),
                    ),
                    ("order_tags".into(), string_array(&entry.order)),
                    (
                        "order_trust".into(),
                        Json::String(trust_name(entry.order_trust).into()),
                    ),
                    ("keys".into(), keys_json(&entry.keys)),
                    (
                        "columns".into(),
                        Json::Array(entry.columns.iter().map(|c| col_json(c, None)).collect()),
                    ),
                ]));
            }
        }
    }

    let secret_names: Vec<String> = policy.secrets.iter().cloned().collect();
    Json::Object(vec![
        ("lock_loaded".into(), Json::Bool(lock.is_some())),
        (
            "policy".into(),
            Json::Object(vec![
                (
                    "min_group_size".into(),
                    Json::Number(policy.min_group_size.to_string()),
                ),
                (
                    "forbid_manual_declassify".into(),
                    Json::Bool(policy.forbid_manual_declassify),
                ),
                ("secrets".into(), string_array(&secret_names)),
            ]),
        ),
        ("entries".into(), Json::Array(entries)),
    ])
}

#[must_use]
pub fn lock_catalog_json(
    policy: &Policy,
    lock: Option<&SchemaLock>,
    filter: &CatalogFilter,
) -> String {
    lock_catalog(policy, lock, filter).to_json_string()
}

fn authorized_access(policy: &Policy, target: &Target, entry: &EntryLock) -> Vec<&'static str> {
    let mut access = Vec::with_capacity(2);
    if policy
        .resolve_read_tags(target)
        .ok()
        .flatten()
        .is_some_and(|grant| entry_tags_within_grant(entry, &grant))
    {
        access.push("read");
    }
    if policy
        .resolve_write_tags(target)
        .ok()
        .flatten()
        .is_some_and(|grant| entry_tags_within_grant(entry, &grant))
    {
        access.push("write");
    }
    access
}

fn access_array(access: &[&'static str]) -> Json {
    Json::Array(access.iter().map(|&s| Json::String(s.to_owned())).collect())
}

fn keys_json(keys: &[Vec<String>]) -> Json {
    Json::Array(keys.iter().map(|k| string_array(k)).collect())
}

fn format_native_type(nt: NativeType) -> String {
    let base = native_type_spelling(nt);
    match nt {
        NativeType::NumericSized { precision, scale } => format!("{base}({precision},{scale})"),
        NativeType::TimestamptzSized(precision) | NativeType::TimestampSized(precision) => {
            format!("{base}({precision})")
        }
        NativeType::TextSized(max_len) => format!("{base}({max_len})"),
        _ => base.to_owned(),
    }
}

fn col_json(col: &ColLock, engine: Option<DbEngine>) -> Json {
    let mut fields = vec![
        ("name".into(), Json::String(col.name.clone())),
        (
            "native_type".into(),
            Json::String(format_native_type(col.native_type)),
        ),
        (
            "base_type".into(),
            Json::String(base_type_name(col.base).into()),
        ),
        ("nullable".into(), Json::Bool(col.nullable)),
        ("tags".into(), string_array(&col.tags)),
        (
            "trust".into(),
            Json::String(trust_name(col.effective_trust()).into()),
        ),
        ("person_id".into(), Json::Bool(col.person_id)),
        ("non_additive".into(), Json::Bool(col.non_additive)),
    ];
    if engine == Some(DbEngine::Postgres) {
        fields.push((
            "narrows_postgres_write".into(),
            Json::Bool(col.native_type.narrows_postgres_write()),
        ));
    }
    Json::Object(fields)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::lock::parse_lock;
    use crate::host::policy::parse_policy;

    #[test]
    fn hides_unauthorized_entries_and_tags_and_exposes_authorized_write_only() -> Result<(), String>
    {
        let lock = parse_lock(
            b"database Store postgres\n\
              table \"hidden_secret\" {\n  row [secret_tag]\n  order []\n  id: bigint [secret_tag]\n  key(.id)\n}\n\
              table \"public_ro\" {\n  row []\n  order []\n  id: bigint []\n  key(.id)\n}\n\
              table \"write_insufficient\" {\n  row [pii, secret_tag]\n  order []\n  id: bigint [pii]\n  key(.id)\n}\n\
              table \"write_only_pii\" {\n  row [pii]\n  order [pii]\n  id: bigint [pii]\n  key(.id)\n}\n\
              file \"staging.csv\" {\n  row [pii]\n  order []\n  id: bigint [pii]\n}\n",
        )
        .map_err(|e| e.to_string())?;
        let policy = parse_policy(
            b"min_group_size 7\n\
              forbid manual_declassify\n\
              allow secret \"hmac_key\"\n\
              allow read db Store \"public_ro\" []\n\
              allow write db Store \"write_only_pii\" [pii]\n\
              allow write db Store \"write_insufficient\" [pii]\n\
              allow read file \"staging.csv\" [pii]\n\
              allow write file \"staging.csv\" [pii]\n",
        )
        .map_err(|e| e.to_string())?;

        let rendered = lock_catalog_json(&policy, Some(&lock), &CatalogFilter::default());
        assert!(!rendered.contains("hidden_secret"));
        assert!(!rendered.contains("write_insufficient"));
        assert!(!rendered.contains("secret_tag"));
        assert!(rendered.contains("\"public_ro\""));
        assert!(rendered.contains("\"write_only_pii\""));
        assert!(rendered.contains("\"staging.csv\""));
        assert!(rendered.contains("\"hmac_key\""));
        assert!(rendered.contains("\"min_group_size\":7"));
        assert!(rendered.contains("\"forbid_manual_declassify\":true"));

        let parsed = crate::frontend::json::parse(&rendered)?;
        let Some(Json::Array(entries)) = parsed.obj_get("entries") else {
            return Err("missing entries array".into());
        };
        assert_eq!(entries.len(), 3);
        let access_of = |name: &str| -> Vec<&str> {
            entries
                .iter()
                .find(|e| matches!(e.obj_get("name"), Some(Json::String(n)) if n == name))
                .and_then(|e| e.obj_get("access"))
                .and_then(|a| match a {
                    Json::Array(xs) => Some(
                        xs.iter()
                            .filter_map(|v| match v {
                                Json::String(s) => Some(s.as_str()),
                                _ => None,
                            })
                            .collect(),
                    ),
                    _ => None,
                })
                .unwrap_or_default()
        };
        assert_eq!(access_of("public_ro"), vec!["read"]);
        assert_eq!(access_of("write_only_pii"), vec!["write"]);
        assert_eq!(access_of("staging.csv"), vec!["read", "write"]);
        Ok(())
    }
}
