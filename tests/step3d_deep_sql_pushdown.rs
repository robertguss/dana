#![forbid(unsafe_code)]

use std::error::Error;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::thread;
use std::time::Duration;

use dana::core::{
    AggKind, AggOp, BigInt, ColSpec, Float64, JoinKind, JoinOn, Literal, PrimOp, ScalarTy, SortDir,
    TableTy, TagSet, WindowFn, WindowItem,
};
use dana::db::postgres::{PostgresDriver, oid};
use dana::db::sqlite::SqliteDriver;
use dana::db::{DbConnection, DbUri, SqlDialect};
use dana::oracle::value::{Val, val_eq};
use dana::plan::{
    SplitPlan, SqlPushdownQuery, explain_exec_plan_with_pushdown, split_exec_plan_pushdown,
};
use dana::runtime::ir::{
    ExecAggItem, ExecAggOp, ExecExpr, ExecPlan, ExecPrimOp, ExecProgram, ExecRowExpr,
};

type Result<T = ()> = std::result::Result<T, Box<dyn Error>>;

fn col(name: &str, ty: ScalarTy) -> ColSpec {
    ColSpec {
        name: name.into(),
        ty,
        tags: TagSet::empty(),
        bucketed: false,
        agg_kind: AggKind::Raw,
    }
}

fn source(table: &str, cols: Vec<ColSpec>) -> ExecPlan {
    ExecPlan::SourceDB {
        cap: Box::new(ExecExpr::Var("db".into())),
        table_name: table.into(),
        schema: TableTy {
            cols,
            ..TableTy::default()
        },
    }
}

fn count_by(input: ExecPlan, key: &str) -> ExecPlan {
    ExecPlan::Summarize {
        input: Box::new(ExecPlan::GroupBy {
            input: Box::new(input),
            keys: vec![key.into()],
        }),
        aggs: vec![ExecAggItem {
            name: "n".into(),
            op: ExecAggOp::Core(AggOp::Count),
            arg: None,
        }],
        distinct_key: None,
    }
}

fn pushed(plan: &ExecPlan, dialect: SqlDialect) -> Result<SqlPushdownQuery> {
    let split = split_exec_plan_pushdown(plan, &ExecProgram::default(), "db", dialect, None);
    let SplitPlan::FullyPushed(query) = split else {
        return Err(format!("expected full pushdown: {split:?}").into());
    };
    Ok(query)
}

fn int(value: i64) -> Val {
    Val::Int(BigInt::from(value))
}

#[test]
fn grouped_top_n_preserves_nulls_and_breaks_ties_by_key() -> Result {
    let mut db = SqliteDriver::open_in_memory()?;
    db.execute("CREATE TABLE t (k TEXT COLLATE NOCASE, unused TEXT)", &[])?;
    db.execute(
        "INSERT INTO t VALUES ('Z','a'), ('b','b'), (NULL,'c'), ('a','d'), ('b','e'), ('z','f')",
        &[],
    )?;
    let plan = count_by(
        source(
            "t",
            vec![
                col("k", ScalarTy::Option(Box::new(ScalarTy::Text))),
                col("unused", ScalarTy::Text),
            ],
        ),
        "k",
    );
    let query = pushed(&plan, SqlDialect::Sqlite)?;
    let result = db.query_rows(&query.sql, &[], &query.out_schema)?;
    assert_eq!(result.rows.len(), 5);
    assert!(val_eq(&result.rows[0].cells[0], &Val::OptNone));
    assert!(val_eq(
        &result.rows[1].cells[0],
        &Val::OptSome(Box::new(Val::Text("Z".into())))
    ));

    let plan = ExecPlan::Limit {
        input: Box::new(ExecPlan::Sort {
            input: Box::new(ExecPlan::Filter {
                input: Box::new(plan),
                pred: ExecRowExpr::Prim {
                    op: ExecPrimOp::Core(PrimOp::Gt),
                    args: vec![
                        ExecRowExpr::Col("n".into()),
                        ExecRowExpr::Lit(Literal::Int(0.into())),
                    ],
                },
            }),
            keys: vec![("n".into(), SortDir::Desc)],
        }),
        n: 2.into(),
    };
    let query = pushed(&plan, SqlDialect::Sqlite)?;
    assert_eq!(query.sql.matches("SELECT ").count(), 1, "{}", query.sql);
    assert!(query.sql.contains("GROUP BY \"k\" COLLATE BINARY HAVING (COUNT(*) > ?) ORDER BY \"n\" DESC NULLS LAST, \"k\" COLLATE BINARY ASC NULLS FIRST LIMIT ?"), "{}", query.sql);
    assert!(!query.sql.contains("unused"));
    let params = query.resolve_params(|_| None, |_| None)?;
    let result = db.query_rows(&query.sql, &params, &query.out_schema)?;
    assert_eq!(result.rows.len(), 2);
    assert!(val_eq(&result.rows[0].cells[1], &int(2)));
    assert!(val_eq(&result.rows[1].cells[0], &Val::OptNone));
    let explain = explain_exec_plan_with_pushdown(
        &plan,
        &ExecProgram::default(),
        "db",
        SqlDialect::Postgres,
        None,
    );
    assert!(
        explain.contains("LIMIT") && explain.contains("HAVING"),
        "{explain}"
    );
    Ok(())
}

#[test]
fn join_prunes_input_columns_and_keeps_join_keys() -> Result {
    let left = source(
        "l",
        vec![
            col("id", ScalarTy::Int),
            col("k", ScalarTy::Int),
            col("left_unused", ScalarTy::Int),
        ],
    );
    let right = source(
        "r",
        vec![col("id", ScalarTy::Int), col("right_unused", ScalarTy::Int)],
    );
    let plan = count_by(
        ExecPlan::Join {
            kind: JoinKind::InnerMany,
            left: Box::new(left),
            right: Box::new(right),
            on: JoinOn::SameKeys(vec!["id".into()]),
            suffixes: None,
        },
        "k",
    );
    let query = pushed(&plan, SqlDialect::Sqlite)?;
    for unused in ["SELECT *", "left_unused", "right_unused"] {
        assert!(!query.sql.contains(unused), "{}", query.sql);
    }
    let mut db = SqliteDriver::open_in_memory()?;
    db.execute(
        "CREATE TABLE l (id INTEGER, k INTEGER, left_unused INTEGER)",
        &[],
    )?;
    db.execute("CREATE TABLE r (id INTEGER, right_unused INTEGER)", &[])?;
    db.execute("INSERT INTO l VALUES (1,2,3), (2,1,4), (3,1,5)", &[])?;
    db.execute("INSERT INTO r VALUES (1,3), (2,4), (2,5)", &[])?;
    let result = db.query_rows(&query.sql, &[], &query.out_schema)?;
    assert_eq!(result.rows.len(), 2);
    assert!(val_eq(&result.rows[0].cells[0], &int(1)));
    assert!(val_eq(&result.rows[0].cells[1], &int(2)));
    Ok(())
}

#[test]
fn rank_uses_partition_order_and_sort_preserves_result_order() -> Result {
    let source = source("t", vec![col("k", ScalarTy::Int), col("v", ScalarTy::Int)]);
    let plan = ExecPlan::Sort {
        input: Box::new(ExecPlan::Window {
            input: Box::new(source),
            items: vec![WindowItem {
                name: "rank".into(),
                win_fn: WindowFn::Rank { col: "v".into() },
                over: vec!["k".into()],
                order: vec![("v".into(), SortDir::Asc)],
            }],
        }),
        keys: vec![
            ("k".into(), SortDir::Asc),
            ("v".into(), SortDir::Asc),
            ("rank".into(), SortDir::Asc),
        ],
    };
    let query = pushed(&plan, SqlDialect::Sqlite)?;
    assert!(
        query
            .sql
            .contains("RANK() OVER (PARTITION BY \"k\" ORDER BY \"v\" ASC NULLS FIRST)"),
        "{}",
        query.sql
    );
    let mut db = SqliteDriver::open_in_memory()?;
    db.execute("CREATE TABLE t(k INTEGER, v INTEGER)", &[])?;
    db.execute(
        "INSERT INTO t VALUES (2,7), (1,9), (1,3), (1,3), (2,1)",
        &[],
    )?;
    let result = db.query_rows(&query.sql, &[], &query.out_schema)?;
    for (row, expected) in result.rows.iter().zip([1, 1, 3, 1, 2]) {
        assert!(val_eq(&row.cells[2], &int(expected)));
    }
    Ok(())
}

fn send(stream: &mut TcpStream, tag: u8, payload: &[u8]) -> std::io::Result<()> {
    stream.write_all(&[tag])?;
    stream.write_all(
        &u32::try_from(payload.len() + 4)
            .expect("small test frame")
            .to_be_bytes(),
    )?;
    stream.write_all(payload)
}

fn recv(stream: &mut TcpStream) -> std::io::Result<(u8, Vec<u8>)> {
    let mut header = [0; 5];
    stream.read_exact(&mut header)?;
    let len = u32::from_be_bytes(header[1..].try_into().expect("length bytes"));
    let mut payload = vec![0; (len - 4) as usize];
    stream.read_exact(&mut payload)?;
    Ok((header[0], payload))
}

fn row_description(oids: &[u32], binary: bool) -> Vec<u8> {
    let mut fields = u16::try_from(oids.len())
        .expect("test columns")
        .to_be_bytes()
        .to_vec();
    for oid in oids {
        fields.extend_from_slice(b"c\0");
        fields.extend_from_slice(&[0; 6]);
        fields.extend_from_slice(&oid.to_be_bytes());
        fields.extend_from_slice(&[0; 6]);
        fields.extend_from_slice(&u16::from(binary).to_be_bytes());
    }
    fields
}

fn row_payload(cells: &[Option<Vec<u8>>]) -> Vec<u8> {
    let mut row = u16::try_from(cells.len())
        .expect("test columns")
        .to_be_bytes()
        .to_vec();
    for cell in cells {
        if let Some(cell) = cell {
            row.extend_from_slice(&i32::try_from(cell.len()).expect("test cell").to_be_bytes());
            row.extend_from_slice(cell);
        } else {
            row.extend_from_slice(&(-1i32).to_be_bytes());
        }
    }
    row
}

#[test]
fn postgres_batch_negotiates_and_decodes_binary_cells() -> Result {
    let types = [
        (oid::BOOL, ScalarTy::Bool),
        (oid::INT2, ScalarTy::Int),
        (oid::INT4, ScalarTy::Int),
        (oid::INT8, ScalarTy::Int),
        (oid::FLOAT4, ScalarTy::Float),
        (oid::FLOAT8, ScalarTy::Float),
        (oid::NUMERIC, ScalarTy::Decimal),
        (oid::TEXT, ScalarTy::Text),
        (oid::VARCHAR, ScalarTy::Text),
        (oid::DATE, ScalarTy::Date),
        (oid::TIMESTAMP, ScalarTy::Timestamp),
        (oid::TIMESTAMPTZ, ScalarTy::Timestamp),
        (oid::UUID, ScalarTy::Text),
        (oid::BYTEA, ScalarTy::Bytes),
    ];
    let oids: Vec<_> = types.iter().map(|(oid, _)| *oid).collect();
    let schema = TableTy {
        cols: types
            .into_iter()
            .enumerate()
            .map(|(i, (_, ty))| col(&format!("c{i}"), ScalarTy::Option(Box::new(ty))))
            .collect(),
        ..TableTy::default()
    };
    let binary_row = vec![
        vec![1],
        (-2i16).to_be_bytes().to_vec(),
        300i32.to_be_bytes().to_vec(),
        i64::MIN.to_be_bytes().to_vec(),
        1.2f32.to_be_bytes().to_vec(),
        (-0.0f64).to_be_bytes().to_vec(),
        [2u16, 0, 0x4000, 18, 12, 3456]
            .into_iter()
            .flat_map(u16::to_be_bytes)
            .collect(),
        "éλ".as_bytes().to_vec(),
        b"a%b_c".to_vec(),
        (-10957i32).to_be_bytes().to_vec(),
        (-946_684_800_000_001i64).to_be_bytes().to_vec(),
        0i64.to_be_bytes().to_vec(),
        (0u8..16).collect(),
        vec![0, 255],
    ];
    let listener = TcpListener::bind("127.0.0.1:0")?;
    let port = listener.local_addr()?.port();
    let server = thread::spawn(move || -> std::io::Result<()> {
        let (mut stream, _) = listener.accept()?;
        stream.set_read_timeout(Some(Duration::from_secs(5)))?;
        let mut size = [0; 4];
        stream.read_exact(&mut size)?;
        stream.read_exact(&mut vec![0; (u32::from_be_bytes(size) - 4) as usize])?;
        send(&mut stream, b'R', &[0; 4])?;
        send(&mut stream, b'Z', b"I")?;
        assert_eq!(recv(&mut stream)?.0, b'P');
        send(&mut stream, b'1', &[])?;
        assert_eq!(recv(&mut stream)?, (b'D', vec![b'S', 0]));
        send(&mut stream, b't', &[0, 0])?;
        send(&mut stream, b'T', &row_description(&oids, false))?;
        assert_eq!(recv(&mut stream)?.0, b'S');
        send(&mut stream, b'Z', b"I")?;
        let (tag, bind) = recv(&mut stream)?;
        assert_eq!(tag, b'B');
        assert_eq!(&bind[..8], &[0, 0, 0, 0, 0, 0, 0, 14]);
        assert_eq!(&bind[8..], [0, 1].repeat(14).as_slice());
        send(&mut stream, b'2', &[])?;
        assert_eq!(recv(&mut stream)?, (b'D', vec![b'P', 0]));
        send(&mut stream, b'T', &row_description(&oids, true))?;
        assert_eq!(recv(&mut stream)?.0, b'E');
        send(
            &mut stream,
            b'D',
            &row_payload(&binary_row.into_iter().map(Some).collect::<Vec<_>>()),
        )?;
        send(&mut stream, b'D', &row_payload(&vec![None; oids.len()]))?;
        send(&mut stream, b'C', b"SELECT 2\0")?;
        assert_eq!(recv(&mut stream)?.0, b'S');
        send(&mut stream, b'Z', b"I")?;
        Ok(())
    });
    let DbUri::Postgres(uri) = DbUri::parse(&format!(
        "postgres://user@127.0.0.1:{port}/db?sslmode=disable"
    ))?
    else {
        return Err("expected Postgres URI".into());
    };
    let mut driver = PostgresDriver::connect(&uri)?;
    let table = driver.query_batches("SELECT binary_cells", &[], &schema, 1)?;
    let rows = table.to_table_val().rows;
    let expected = [
        Val::Bool(true),
        int(-2),
        int(300),
        int(i64::MIN),
        Val::Float(Float64::from_f64(f64::from(1.2f32))),
        Val::Float(Float64::from_f64(-0.0)),
        Val::Decimal(BigInt::from(-12_345_600_000_000_000_000i128)),
        Val::Text("éλ".into()),
        Val::Text("a%b_c".into()),
        Val::Date(0.into()),
        Val::Timestamp((-1).into()),
        Val::Timestamp(BigInt::from(946_684_800_000_000i64)),
        Val::Text("00010203-0405-0607-0809-0a0b0c0d0e0f".into()),
        Val::Bytes(vec![0, 255]),
    ];
    assert_eq!(rows.len(), 2);
    for (cell, expected) in rows[0].cells.iter().zip(expected) {
        assert!(val_eq(cell, &Val::OptSome(Box::new(expected))), "{cell:?}");
    }
    assert!(rows[1].cells.iter().all(|cell| val_eq(cell, &Val::OptNone)));
    server.join().expect("mock Postgres server")?;
    Ok(())
}

#[test]
fn summarize_matches_the_surface_oracle_and_both_vm_paths() -> Result {
    use std::fs;
    use std::process::Command;

    let dir = std::env::temp_dir().join(format!("dana-step3d-parity-{}", std::process::id()));
    fs::create_dir(&dir)?;
    struct Fixture(std::path::PathBuf);
    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    let fixture = Fixture(dir);
    let script = r#"module Parity

schema Sample
  k: Text?
  sub: Int
end

fn main(db: ReadDB(Test), console: Console) : Int
  summary = db.table(Sample)
    |> group_by(.sub, .k)
    |> summarize(n: count())
  console.print_table(summary)
  0
end
"#;
    fs::write(fixture.0.join("parity.dana"), script)?;
    fs::write(
        fixture.0.join("local.dana"),
        script.replace(
            "|> group_by",
            "|> where(.sub + 1 > 0)
    |> group_by",
        ),
    )?;
    let database = format!("Test=sqlite://{}", fixture.0.join("data.db").display());
    let mut conn =
        dana::db::open_connection(database.split_once('=').expect("database binding").1)?;
    conn.execute("CREATE TABLE Sample (k TEXT, sub INTEGER NOT NULL)", &[])?;
    conn.execute(
        "INSERT INTO Sample VALUES ('z', 0), ('b', 1), (NULL, 9), ('a', 3), ('b', 1)",
        &[],
    )?;
    let run = |file: &str, flags: &[&str]| -> Result<String> {
        let output = Command::new(env!("CARGO_BIN_EXE_dana"))
            .current_dir(&fixture.0)
            .arg("run")
            .args(flags)
            .args(["--db", &database, file])
            .output()?;
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        Ok(String::from_utf8(output.stdout)?)
    };
    let oracle = run("parity.dana", &["--oracle"])?;
    assert_eq!(run("local.dana", &[])?, oracle);
    assert_eq!(run("parity.dana", &[])?, oracle);
    Ok(())
}

#[test]
fn postgres_explains_indexable_prefix_and_ordered_set_aggregates() -> Result {
    let scan = source("t", vec![col("k", ScalarTy::Text), col("v", ScalarTy::Int)]);
    let filter = ExecPlan::Filter {
        input: Box::new(scan),
        pred: ExecRowExpr::Prim {
            op: ExecPrimOp::StartsWithText,
            args: vec![
                ExecRowExpr::Col("k".into()),
                ExecRowExpr::Lit(Literal::Text("é%_".into())),
            ],
        },
    };
    let query = pushed(&filter, SqlDialect::Postgres)?;
    assert!(
        query.sql.contains("\"k\" ^@ CAST($1 AS TEXT)"),
        "{}",
        query.sql
    );
    assert!(!query.sql.contains("é%_"));
    let plan = ExecPlan::Summarize {
        input: Box::new(ExecPlan::GroupBy {
            input: Box::new(filter),
            keys: vec!["k".into()],
        }),
        aggs: vec![ExecAggItem {
            name: "median".into(),
            op: ExecAggOp::Core(AggOp::Median),
            arg: Some(ExecRowExpr::Col("v".into())),
        }],
        distinct_key: None,
    };
    let query = pushed(&plan, SqlDialect::Postgres)?;
    assert_eq!(query.sql.matches("PERCENTILE_DISC").count(), 2);
    assert!(query.sql.contains("WITHIN GROUP (ORDER BY \"v\" DESC)"));
    Ok(())
}

#[test]
fn bounded_int_pushes_without_enabling_unbounded_overflow() -> Result {
    use dana::runtime::ir::ExecDeriveItem;

    let column = ExecRowExpr::Col("v".into());
    let lit = |value: i64| ExecRowExpr::Lit(Literal::Int(value.into()));
    let scan = source("t", vec![col("v", ScalarTy::Int)]);
    let derive = |left: ExecRowExpr| ExecPlan::Derive {
        input: Box::new(scan.clone()),
        items: vec![ExecDeriveItem::ColExpr {
            name: "doubled".into(),
            spec: col("doubled", ScalarTy::Int),
            expr: Box::new(ExecRowExpr::Prim {
                op: ExecPrimOp::Core(PrimOp::MulInt),
                args: vec![left, lit(2)],
            }),
        }],
    };
    assert!(matches!(
        split_exec_plan_pushdown(
            &derive(column.clone()),
            &ExecProgram::default(),
            "db",
            SqlDialect::Sqlite,
            None
        ),
        SplitPlan::Hybrid { .. }
    ));
    let plan = derive(ExecRowExpr::Prim {
        op: ExecPrimOp::ClampInt,
        args: vec![column, lit(-5), lit(5)],
    });
    let query = pushed(&plan, SqlDialect::Sqlite)?;
    let mut db = SqliteDriver::open_in_memory()?;
    db.execute("CREATE TABLE t (v INTEGER)", &[])?;
    db.execute(
        "INSERT INTO t VALUES (9223372036854775807), (-9223372036854775808), (1)",
        &[],
    )?;
    let params = query.resolve_params(|_| None, |_| None)?;
    let result = db.query_rows(&query.sql, &params, &query.out_schema)?;
    for (row, expected) in result.rows.iter().zip([10, -10, 2]) {
        assert!(val_eq(&row.cells[1], &int(expected)));
    }
    Ok(())
}

#[test]
#[ignore = "requires DANA_TEST_POSTGRES_URL"]
fn live_postgres_grouped_top_n_and_interpolated_percentile() -> Result {
    let DbUri::Postgres(uri) = DbUri::parse(&std::env::var("DANA_TEST_POSTGRES_URL")?)? else {
        return Err("expected Postgres URI".into());
    };
    let mut conn = PostgresDriver::connect(&uri)?;
    let float4 = TableTy {
        cols: vec![col("value", ScalarTy::Float)],
        ..TableTy::default()
    };
    let sql = "SELECT 1.2::REAL AS value";
    let binary = conn.query_batches(sql, &[], &float4, 1)?.to_table_val();
    let text = conn.query_rows(sql, &[], &float4)?;
    assert!(val_eq(&binary.rows[0].cells[0], &text.rows[0].cells[0]));

    conn.execute(
        "CREATE TEMP TABLE step3d_t (k TEXT NOT NULL, v BIGINT NOT NULL)",
        &[],
    )?;
    conn.execute(
        "INSERT INTO step3d_t VALUES ('b', 2), ('a', 1), ('a', 4), ('a', 6), ('b', 5), ('b', 8)",
        &[],
    )?;
    let plan = ExecPlan::Limit {
        input: Box::new(ExecPlan::Sort {
            input: Box::new(ExecPlan::Summarize {
                input: Box::new(ExecPlan::GroupBy {
                    input: Box::new(source(
                        "step3d_t",
                        vec![col("k", ScalarTy::Text), col("v", ScalarTy::Int)],
                    )),
                    keys: vec!["k".into()],
                }),
                aggs: vec![
                    ExecAggItem {
                        name: "n".into(),
                        op: ExecAggOp::Core(AggOp::Count),
                        arg: None,
                    },
                    ExecAggItem {
                        name: "p".into(),
                        op: ExecAggOp::Core(AggOp::Percentile(Float64::from_f64(0.75))),
                        arg: Some(ExecRowExpr::Col("v".into())),
                    },
                ],
                distinct_key: None,
            }),
            keys: vec![("n".into(), SortDir::Desc)],
        }),
        n: 1.into(),
    };
    let query = pushed(&plan, SqlDialect::Postgres)?;
    assert_eq!(query.sql.matches("SELECT ").count(), 1, "{}", query.sql);
    let params = query.resolve_params(|_| None, |_| None)?;
    let binary = conn
        .query_batches(&query.sql, &params, &query.out_schema, 1)?
        .to_table_val();
    let text = conn.query_rows(&query.sql, &params, &query.out_schema)?;
    assert_eq!(binary.rows.len(), 1);
    assert!(
        binary.rows[0]
            .cells
            .iter()
            .zip(&text.rows[0].cells)
            .all(|(a, b)| val_eq(a, b))
    );
    assert!(val_eq(&binary.rows[0].cells[0], &Val::Text("a".into())));
    assert!(val_eq(
        &binary.rows[0].cells[2],
        &Val::OptSome(Box::new(Val::Float(Float64::from_f64(5.0))))
    ));
    Ok(())
}
