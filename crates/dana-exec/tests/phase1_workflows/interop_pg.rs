#![forbid(unsafe_code)]

use crate::TempDir;
use crate::common::EphemeralPostgres;
use dana_core::frontend::check_source;
use dana_core::frontend::json::{self, Json};
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_exec::db::parse_postgres_uri;
use dana_exec::db::postgres::PostgresClient;
use dana_exec::formats::parquet::ParquetCompression;
use dana_exec::formats::parquet::thrift::{
    ColumnChunk, ColumnMetaData, CompactWriter, CompressionCodec, DataPageHeaderV2, Encoding,
    FileMetaData, LogicalType, PageHeader, PageType, PhysicalType, Repetition, RowGroup,
    SchemaElement,
};
use dana_exec::plan::analyze_program;
use dana_exec::runtime::schema_sync::{SchemaSyncConfig, run_schema_sync_with_notices};
use dana_exec::runtime::{RunConfig, run_with_config, run_with_config_opts};
use std::collections::BTreeMap;
use std::env;
use std::error::Error;
use std::fs;
use std::path::Path;
use std::process::Command;

fn encode_uvarint(mut v: u64, out: &mut Vec<u8>) {
    loop {
        let mut b = (v & 0x7F) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn encode_zigzag_i64(v: i64, out: &mut Vec<u8>) {
    encode_uvarint(((v << 1) ^ (v >> 63)) as u64, out);
}

fn snappy_literal_only(raw: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    encode_uvarint(raw.len() as u64, &mut out);
    for chunk in raw.chunks(60) {
        out.push(((chunk.len() - 1) as u8) << 2);
        out.extend_from_slice(chunk);
    }
    out
}

fn encode_delta_const_step(first: i64, step: i64, count: usize) -> Vec<u8> {
    let mut out = Vec::new();
    encode_uvarint(128, &mut out);
    encode_uvarint(4, &mut out);
    encode_uvarint(count as u64, &mut out);
    encode_zigzag_i64(first, &mut out);
    if count > 1 {
        encode_zigzag_i64(step, &mut out);
        out.extend_from_slice(&[0u8; 4]);
    }
    out
}

fn encode_delta_len_strings(items: &[&[u8]]) -> Vec<u8> {
    let len = items.first().map_or(0, |s| s.len()) as i64;
    let mut out = encode_delta_const_step(len, 0, items.len());
    for s in items {
        out.extend_from_slice(s);
    }
    out
}

fn write_v2_snappy_page(
    buf: &mut Vec<u8>,
    num_values: i32,
    raw: &[u8],
    encoding: Encoding,
) -> (i64, i64) {
    let off = buf.len() as i64;
    let comp = snappy_literal_only(raw);
    let ph = PageHeader {
        page_type: PageType::DataPageV2,
        uncompressed_page_size: raw.len() as i32,
        compressed_page_size: comp.len() as i32,
        crc: None,
        data_page_header: None,
        dictionary_page_header: None,
        data_page_header_v2: Some(DataPageHeaderV2 {
            num_values,
            num_nulls: 0,
            num_rows: num_values,
            encoding,
            definition_levels_byte_length: 0,
            repetition_levels_byte_length: 0,
            is_compressed: Some(true),
            statistics: None,
        }),
    };
    let mut w = CompactWriter::new();
    w.write_page_header(&ph);
    buf.extend_from_slice(&w.into_bytes());
    buf.extend_from_slice(&comp);
    (off, buf.len() as i64 - off)
}

fn build_snappy_delta_extra_parquet() -> Vec<u8> {
    let mut file = b"PAR1".to_vec();
    let id_raw = encode_delta_const_step(100, 10, 3);
    let (id_off, id_len) = write_v2_snappy_page(&mut file, 3, &id_raw, Encoding::DeltaBinaryPacked);

    let extra_raw = encode_delta_const_step(1, 1, 3);
    let (ex_off, ex_len) =
        write_v2_snappy_page(&mut file, 3, &extra_raw, Encoding::DeltaBinaryPacked);

    let lbl_raw = encode_delta_len_strings(&[b"dept_a", b"dept_b", b"dept_c"]);
    let (lbl_off, lbl_len) =
        write_v2_snappy_page(&mut file, 3, &lbl_raw, Encoding::DeltaLengthByteArray);

    let schema = vec![
        SchemaElement {
            name: "schema".into(),
            num_children: Some(3),
            ..SchemaElement::default()
        },
        SchemaElement {
            physical_type: Some(PhysicalType::Int64),
            repetition_type: Some(Repetition::Required),
            name: "id".into(),
            ..SchemaElement::default()
        },
        SchemaElement {
            repetition_type: Some(Repetition::Optional),
            name: "extra_struct".into(),
            num_children: Some(1),
            ..SchemaElement::default()
        },
        SchemaElement {
            physical_type: Some(PhysicalType::Int64),
            repetition_type: Some(Repetition::Required),
            name: "inner_k".into(),
            ..SchemaElement::default()
        },
        SchemaElement {
            physical_type: Some(PhysicalType::ByteArray),
            repetition_type: Some(Repetition::Required),
            name: "dept".into(),
            converted_type: Some(0),
            logical_type: Some(LogicalType::String),
            ..SchemaElement::default()
        },
    ];
    let mk_chunk =
        |pt: PhysicalType, path: &[&str], enc: Encoding, off: i64, len: i64| ColumnChunk {
            file_path: None,
            file_offset: off,
            meta_data: Some(ColumnMetaData {
                physical_type: pt,
                encodings: vec![enc],
                path_in_schema: path.iter().map(|s| (*s).to_owned()).collect(),
                codec: CompressionCodec::Snappy,
                num_values: 3,
                total_uncompressed_size: len,
                total_compressed_size: len,
                key_value_metadata: vec![],
                data_page_offset: off,
                index_page_offset: None,
                dictionary_page_offset: None,
                statistics: None,
            }),
        };
    let meta = FileMetaData {
        version: 2,
        schema,
        num_rows: 3,
        row_groups: vec![RowGroup {
            columns: vec![
                mk_chunk(
                    PhysicalType::Int64,
                    &["id"],
                    Encoding::DeltaBinaryPacked,
                    id_off,
                    id_len,
                ),
                mk_chunk(
                    PhysicalType::Int64,
                    &["extra_struct", "inner_k"],
                    Encoding::DeltaBinaryPacked,
                    ex_off,
                    ex_len,
                ),
                mk_chunk(
                    PhysicalType::ByteArray,
                    &["dept"],
                    Encoding::DeltaLengthByteArray,
                    lbl_off,
                    lbl_len,
                ),
            ],
            total_byte_size: file.len() as i64,
            num_rows: 3,
            file_offset: None,
            total_compressed_size: None,
            ordinal: Some(0),
        }],
        key_value_metadata: vec![],
        created_by: Some("dana-phase1-test".into()),
        has_type_defined_column_orders: false,
    };
    let mut fw = CompactWriter::new();
    fw.write_file_metadata(&meta);
    let footer = fw.into_bytes();
    file.extend_from_slice(&footer);
    file.extend_from_slice(&(footer.len() as u32).to_le_bytes());
    file.extend_from_slice(b"PAR1");
    file
}

fn run_parquet_ignore_job(dir: &Path, filename: &str) -> Result<String, Box<dyn Error>> {
    let lock = parse_lock(
        format!(
            "file \"{filename}\" {{\n  row []\n  order []\n  id: bigint []\n  dept: text [trusted]\n  key(.id)\n}}\n"
        )
        .as_bytes(),
    )?;
    let policy = parse_policy(format!("allow read file \"{filename}\" []\n").as_bytes())?;
    let job = dir.join(format!("job_{filename}.dana"));
    fs::write(
        &job,
        format!(
            "schema Ev {{\n  id: Int\n  dept: Text\n  key(.id)\n}}\n\
             source ev = file(\"{filename}\", extra_columns: ignore) as Ev\n\
             pipeline p = ev.ok |> summarize(n: count(), total_id: sum(.id))\n\
             sink out = stdout from p\n"
        ),
    )?;
    let cfg = RunConfig {
        file: job,
        policy,
        lock: Some(lock),
        root: Some(dir.to_path_buf()),
        db_bindings: BTreeMap::new(),
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    Ok(run_with_config(&cfg)?)
}

fn has_cmd(bin: &str, args: &[&str]) -> bool {
    Command::new(bin)
        .args(args)
        .output()
        .is_ok_and(|o| o.status.success())
}

#[test]
fn workflow_b_parquet_snappy_delta_extra_columns_ignore() -> Result<(), Box<dyn Error>> {
    let dir = TempDir::new("workflow_b_pq")?;
    fs::write(
        dir.0.join("synth_snappy_delta.parquet"),
        build_snappy_delta_extra_parquet(),
    )?;
    let synth_out = run_parquet_ignore_job(&dir.0, "synth_snappy_delta.parquet")?;
    assert!(synth_out.contains("3,330"), "{synth_out}");

    let required = env::var("DANA_REQUIRE_PARQUET_INTEROP").as_deref() == Ok("1");
    let has_duckdb = has_cmd("duckdb", &["--version"]);
    let has_pyarrow = has_cmd("python3", &["-c", "import pyarrow, pyarrow.parquet"]);
    if !(has_duckdb && has_pyarrow) {
        if required {
            return Err("DANA_REQUIRE_PARQUET_INTEROP=1 requires both DuckDB and PyArrow".into());
        }
        return Ok(());
    }

    let duck_path = dir.0.join("duck_snappy_v2.parquet");
    let duck_sql = format!(
        "COPY (SELECT i::BIGINT AS id, ('dept_' || (i % 3)::VARCHAR) AS dept, {{'k': i, 'tag': 'x'}} AS extra_meta FROM range(1, 101) t(i)) TO '{}' (FORMAT PARQUET, COMPRESSION 'SNAPPY', PARQUET_VERSION V2);",
        duck_path.to_str().ok_or("utf8")?
    );
    let dp = Command::new("duckdb").args(["-c", &duck_sql]).output()?;
    assert!(dp.status.success(), "duckdb export failed: {dp:?}");
    let duck_out = run_parquet_ignore_job(&dir.0, "duck_snappy_v2.parquet")?;
    assert!(duck_out.contains("100,5050"), "{duck_out}");

    let pa_path = dir.0.join("pyarrow_snappy_delta.parquet");
    let py_script = format!(
        "import pyarrow as pa, pyarrow.parquet as pq\n\
         t = pa.table({{'id': pa.array(list(range(1, 51)), type=pa.int64()), \
         'dept': pa.array(['dept_' + str(i % 4) for i in range(1, 51)], type=pa.string()), \
         'extra_nested': pa.array([{{'a': i, 'b': 'y'}} for i in range(1, 51)])}})\n\
         pq.write_table(t, r'{}', compression='snappy', version='2.6', \
         use_dictionary=False, column_encoding={{'id': 'DELTA_BINARY_PACKED', 'dept': 'DELTA_BYTE_ARRAY'}})\n",
        pa_path.to_str().ok_or("utf8")?
    );
    let pp = Command::new("python3").args(["-c", &py_script]).output()?;
    assert!(
        pp.status.success(),
        "pyarrow export failed: {}",
        String::from_utf8_lossy(&pp.stderr)
    );
    let pa_out = run_parquet_ignore_job(&dir.0, "pyarrow_snappy_delta.parquet")?;
    assert!(pa_out.contains("50,1275"), "{pa_out}");
    Ok(())
}

const WF_A_LOCK: &[u8] = br#"database InstPg postgres
table "active_orders_v" {
  row []
  order []
  id: uuid ? [trusted]
  created_at: timestamp ? []
  amount: bigint ? []
}
table "orders_wide" {
  row []
  order []
  id: uuid [trusted]
  created_at: timestamp []
  amount: bigint []
  key(.id)
}
"#;

const WF_A_POLICY: &[u8] = br#"allow read db InstPg "orders_wide" []
allow read db InstPg "active_orders_v" []
"#;

const WF_A_TBL_JOB: &str = r#"schema OrderRow {
  id: Text
  created_at: Timestamp
  amount: Int
  key(.id)
}
source orders = db(InstPg, "orders_wide") as OrderRow
pipeline p_tbl = orders |> where(.amount >= 100) |> sort(asc(.id))
sink out_tbl = stdout from p_tbl
"#;

const WF_A_VIEW_JOB: &str = r#"schema ViewOrder {
  id: Text?
  created_at: Timestamp?
  amount: Int?
}
source active_v = db(InstPg, "active_orders_v") as ViewOrder
pipeline p_vw = active_v |> summarize(n: count(), total: sum(.amount))
sink out_vw = stdout from p_vw
"#;

const WF_A_COMBINED_JOB: &str = r#"schema OrderRow {
  id: Text
  created_at: Timestamp
  amount: Int
  key(.id)
}
schema ViewOrder {
  id: Text?
  created_at: Timestamp?
  amount: Int?
}
source orders = db(InstPg, "orders_wide") as OrderRow
source active_v = db(InstPg, "active_orders_v") as ViewOrder
pipeline p_tbl = orders |> where(.amount >= 100) |> sort(asc(.id))
pipeline p_vw = active_v |> summarize(n: count(), total: sum(.amount))
sink out_tbl = stdout from p_tbl
sink out_vw = stdout from p_vw
"#;

#[test]
fn workflow_a_postgres_wide_tables_views_uuid_naive_timestamp() -> Result<(), Box<dyn Error>> {
    let lock = parse_lock(WF_A_LOCK)?;
    let policy = parse_policy(WF_A_POLICY)?;
    let tbl_unit = check_source(WF_A_TBL_JOB.as_bytes(), &policy, Some(&lock))
        .map_err(|d| d.render(Some(WF_A_TBL_JOB)))?;
    assert_eq!(tbl_unit.program.sinks.len(), 1);
    let vw_unit = check_source(WF_A_VIEW_JOB.as_bytes(), &policy, Some(&lock))
        .map_err(|d| d.render(Some(WF_A_VIEW_JOB)))?;
    assert_eq!(vw_unit.program.sinks.len(), 1);
    let comb_unit = check_source(WF_A_COMBINED_JOB.as_bytes(), &policy, Some(&lock))
        .map_err(|d| d.render(Some(WF_A_COMBINED_JOB)))?;
    assert_eq!(comb_unit.program.sinks.len(), 2);

    let Some(pg) = EphemeralPostgres::start_or_skip()? else {
        return Ok(());
    };
    let uri = parse_postgres_uri(&pg.uri_verify_full())?;
    let mut pgc = PostgresClient::connect(&uri)?;
    pgc.execute(
        "CREATE TABLE orders_wide (\
            id UUID PRIMARY KEY,\
            created_at TIMESTAMP NOT NULL,\
            amount BIGINT NOT NULL,\
            raw_payload JSONB NOT NULL DEFAULT '{\"k\":1}'::jsonb,\
            tags TEXT[] NOT NULL DEFAULT ARRAY['erp'],\
            doubled BIGINT GENERATED ALWAYS AS (amount * 2) STORED\
        )",
        &[],
    )?;
    pgc.execute(
        "INSERT INTO orders_wide (id, created_at, amount) VALUES \
            ('00000000-0000-0000-0000-000000000001', '2026-01-15 08:30:00.125000', 120),\
            ('00000000-0000-0000-0000-000000000002', '2026-01-16 09:45:00.000000', 50),\
            ('00000000-0000-0000-0000-000000000003', '2026-01-17 10:00:00.500000', 280)",
        &[],
    )?;
    pgc.execute(
        "CREATE VIEW active_orders_v AS SELECT id, created_at, amount FROM orders_wide WHERE amount >= 100",
        &[],
    )?;

    let pg_dbs = BTreeMap::from([("InstPg".to_owned(), pg.uri_verify_full())]);
    let (synced, notices) = run_schema_sync_with_notices(&SchemaSyncConfig {
        db_bindings: pg_dbs.clone(),
        existing_lock: None,
        policy: None,
        pg_schemas: vec!["public".to_owned()],
    })?;
    assert!(notices.iter().any(|n| n.contains("raw_payload")));
    assert!(notices.iter().any(|n| n.contains("tags")));
    assert!(notices.iter().any(|n| n.contains("doubled")));
    let synced_lock = parse_lock(synced.as_bytes())?;
    assert!(synced_lock.lookup_db("InstPg", "active_orders_v").is_some());

    let dir = TempDir::new("workflow_a_pg")?;
    let tbl_path = dir.0.join("wf_a_tbl.dana");
    fs::write(&tbl_path, WF_A_TBL_JOB)?;
    let cfg = RunConfig {
        file: tbl_path,
        policy,
        lock: Some(lock),
        root: None,
        db_bindings: pg_dbs,
        secret_files: BTreeMap::new(),
        params: BTreeMap::new(),
        allow_export: false,
        parquet_compression: ParquetCompression::Zstd,
    };
    let pushed = run_with_config_opts(&cfg, true)?;
    let vm = run_with_config_opts(&cfg, false)?;
    assert_eq!(pushed, vm);
    assert!(pushed.contains("00000000-0000-0000-0000-000000000001,2026-01-15T08:30:00.125Z,120"));

    let vw_path = dir.0.join("wf_a_vw.dana");
    fs::write(&vw_path, WF_A_VIEW_JOB)?;
    let vw_cfg = RunConfig {
        file: vw_path,
        ..cfg.clone()
    };
    let vw_pushed = run_with_config_opts(&vw_cfg, true)?;
    let vw_vm = run_with_config_opts(&vw_cfg, false)?;
    assert_eq!(vw_pushed, vw_vm);
    assert!(vw_pushed.contains("2,400"), "{vw_pushed}");

    let comb_path = dir.0.join("wf_a_combined.dana");
    fs::write(&comb_path, WF_A_COMBINED_JOB)?;
    let comb_cfg = RunConfig {
        file: comb_path,
        ..cfg
    };
    for pushdown in [true, false] {
        let err = run_with_config_opts(&comb_cfg, pushdown)
            .err()
            .ok_or("reading base table and view over it in one job must fail")?;
        assert!(
            err.contains("alias the same PostgreSQL table"),
            "pushdown={pushdown} err={err}"
        );
    }
    Ok(())
}

fn collect_plan_node_types(v: &Json, out: &mut Vec<String>) {
    match v {
        Json::Array(items) => {
            for item in items {
                collect_plan_node_types(item, out);
            }
        }
        Json::Object(entries) => {
            for (k, val) in entries {
                if k == "Node Type"
                    && let Json::String(s) = val
                {
                    out.push(s.clone());
                } else if k == "Plan" || k == "Plans" {
                    collect_plan_node_types(val, out);
                }
            }
        }
        _ => {}
    }
}

#[test]
fn postgres_explain_json_index_scan_proof_bigint_and_int4() -> Result<(), Box<dyn Error>> {
    let lock = parse_lock(
        br#"database IdxPg postgres
table "items_bigint" {
  row []
  order []
  id: bigint []
  label: text [trusted]
  key(.id)
}
table "items_int4" {
  row []
  order []
  id: integer []
  label: text [trusted]
  key(.id)
}
"#,
    )?;
    let policy = parse_policy(
        b"allow read db IdxPg \"items_bigint\" []\nallow read db IdxPg \"items_int4\" []\n",
    )?;
    let job_for = |tbl: &str| {
        format!(
            "schema Item {{\n  id: Int\n  label: Text\n  key(.id)\n}}\n\
             source s = db(IdxPg, \"{tbl}\") as Item\n\
             pipeline p = s |> where(.id == 2500)\n\
             sink out = stdout from p\n"
        )
    };

    let mut compiled = Vec::new();
    for tbl in ["items_bigint", "items_int4"] {
        let src = job_for(tbl);
        let unit =
            check_source(src.as_bytes(), &policy, Some(&lock)).map_err(|d| d.render(Some(&src)))?;
        let plan = analyze_program(&unit.program, Some(&lock));
        assert_eq!(plan.groups.len(), 1, "{tbl}: {:?}", plan.groups);
        let grp = &plan.groups[0];
        assert!(!grp.sql.contains("ROW_NUMBER("), "{tbl}: {}", grp.sql);
        assert!(!grp.sql.contains("AS MATERIALIZED"), "{tbl}: {}", grp.sql);
        assert!(
            !grp.sql.contains("CAST(\"id\" AS BIGINT)"),
            "{tbl}: {}",
            grp.sql
        );
        assert!(
            !grp.sql.contains("IS NOT DISTINCT FROM"),
            "{tbl}: {}",
            grp.sql
        );
        assert!(
            grp.sql.contains("(\"id\") = ($1::bigint)"),
            "{tbl}: {}",
            grp.sql
        );
        compiled.push((tbl, src, grp.sql.clone(), grp.params.clone()));
    }

    let Some(pg) = EphemeralPostgres::start_or_skip()? else {
        return Ok(());
    };
    let uri = parse_postgres_uri(&pg.uri_verify_full())?;
    let mut pgc = PostgresClient::connect(&uri)?;
    pgc.execute(
        "CREATE TABLE items_bigint (id BIGINT PRIMARY KEY, label TEXT NOT NULL)",
        &[],
    )?;
    pgc.execute(
        "INSERT INTO items_bigint SELECT g, 'big_' || g FROM generate_series(1, 5000) AS g",
        &[],
    )?;
    pgc.execute("ANALYZE items_bigint", &[])?;

    pgc.execute(
        "CREATE TABLE items_int4 (id INTEGER PRIMARY KEY, label TEXT NOT NULL)",
        &[],
    )?;
    pgc.execute(
        "INSERT INTO items_int4 SELECT g, 'i4_' || g FROM generate_series(1, 5000) AS g",
        &[],
    )?;
    pgc.execute("ANALYZE items_int4", &[])?;

    let dir = TempDir::new("pg_explain_idx")?;
    let pg_dbs = BTreeMap::from([("IdxPg".to_owned(), pg.uri_verify_full())]);

    for (tbl, src, sql, params) in compiled {
        let explain_sql = format!("EXPLAIN (FORMAT JSON) {sql}");
        let mut plan_json_text = String::new();
        pgc.query_rows_text(&explain_sql, &params, |_, cells| {
            if let Some(Some(bytes)) = cells.first() {
                plan_json_text.push_str(std::str::from_utf8(bytes).map_err(|e| e.to_string())?);
            }
            Ok(())
        })?;
        let parsed = json::parse(plan_json_text.trim())?;
        let mut nodes = Vec::new();
        collect_plan_node_types(&parsed, &mut nodes);
        assert!(
            nodes
                .iter()
                .any(|n| n == "Index Scan" || n == "Index Only Scan"),
            "{tbl} did not use Index Scan; nodes={nodes:?}\nsql={sql}\nplan={plan_json_text}"
        );
        assert!(
            !nodes.iter().any(|n| n == "Seq Scan"),
            "{tbl} unexpectedly used Seq Scan; nodes={nodes:?}\nsql={sql}\nplan={plan_json_text}"
        );

        let job_path = dir.0.join(format!("{tbl}.dana"));
        fs::write(&job_path, &src)?;
        let cfg = RunConfig {
            file: job_path,
            policy: policy.clone(),
            lock: Some(lock.clone()),
            root: None,
            db_bindings: pg_dbs.clone(),
            secret_files: BTreeMap::new(),
            params: BTreeMap::new(),
            allow_export: false,
            parquet_compression: ParquetCompression::Zstd,
        };
        let pushed = run_with_config_opts(&cfg, true)?;
        let vm = run_with_config_opts(&cfg, false)?;
        assert_eq!(pushed, vm);
        assert!(pushed.contains("2500"), "{tbl}: {pushed}");
    }
    Ok(())
}
