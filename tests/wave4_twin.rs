use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use dana::cli::query::{QueryOutputFormat, QueryRequest, execute_query};
use dana::core::syntax::{ScalarTy, TagSet};
use dana::formats::glob::{InstantLoadOpts, load_instant_source};
use dana::formats::time::parse_iso_date;
use dana::formats::twin::{
    TwinExtractOpts, TwinOutputFormat, TwinSynthOpts, extract_multi_table_profile, synthesize_twin,
};
use dana::oracle::value::Val;

type TestResult = Result<(), String>;

struct TypedTwin {
    dir: PathBuf,
    source_spec: String,
    twin_spec: String,
}

fn typed_source_and_sqlite_twin(tag: &str) -> Result<TypedTwin, String> {
    let dir = std::env::temp_dir().join(format!("dana_w4_twin_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;

    let mut csv = String::from(
        "order_id,signup_date,placed_at,active,unit_price,score,region,note,amount_cents\n",
    );
    for i in 1..=40 {
        let day = i % 28 + 1;
        let active = i % 2 == 0;
        let region = if active { "East" } else { "West" };
        let note = if i % 4 == 0 { "" } else { "ok" };
        let amount_cents = 100 + i * 50;
        csv.push_str(&format!(
            "{i},2025-01-{day:02},2026-01-{day:02}T06:15:00Z,{active},{i}.25,{i}.5e1,{region},{note},{amount_cents}\n"
        ));
    }
    let source = dir.join("orders.csv");
    fs::write(&source, csv).map_err(|e| e.to_string())?;
    let source_spec = source.display().to_string();

    let loaded = load_instant_source(&source_spec, &dir, &InstantLoadOpts::default())?;
    let profile = extract_multi_table_profile(
        &[("orders".to_string(), loaded.table.to_table_val())],
        &TwinExtractOpts::default(),
    );
    let twin = dir.join("twin.sqlite");
    synthesize_twin(
        &profile,
        &twin,
        &TwinSynthOpts {
            format: TwinOutputFormat::Sqlite,
            ..TwinSynthOpts::default()
        },
    )?;

    Ok(TypedTwin {
        twin_spec: format!("{}::orders", twin.display()),
        dir,
        source_spec,
    })
}

fn column_types(spec: &str, dir: &Path) -> Result<Vec<(String, ScalarTy)>, String> {
    let loaded = load_instant_source(spec, dir, &InstantLoadOpts::default())?;
    Ok(loaded
        .table
        .cols
        .iter()
        .map(|c| (c.name.clone(), c.ty.clone()))
        .collect())
}

fn run_query(spec: &str, pipeline: &str, dir: &Path) -> TestResult {
    execute_query(
        &QueryRequest {
            source_spec: spec.to_string(),
            pipeline: pipeline.to_string(),
            format: QueryOutputFormat::Table,
            out_file: None,
            graduate_path: None,
            allowed_show: TagSet::empty(),
            load_opts: InstantLoadOpts::default(),
        },
        dir,
        None,
    )
    .map(|_| ())
    .map_err(|e| format!("`{pipeline}` on `{spec}`: {e}"))
}

#[test]
fn sqlite_twin_reads_back_with_source_types_and_nullability() -> TestResult {
    let t = typed_source_and_sqlite_twin("types")?;
    let source = column_types(&t.source_spec, &t.dir)?;
    let expected: Vec<(String, ScalarTy)> = [
        ("order_id", ScalarTy::Int),
        ("signup_date", ScalarTy::Date),
        ("placed_at", ScalarTy::Timestamp),
        ("active", ScalarTy::Bool),
        ("unit_price", ScalarTy::Decimal),
        ("score", ScalarTy::Float),
        ("region", ScalarTy::Text),
        ("note", ScalarTy::Option(Box::new(ScalarTy::Text))),
        ("amount_cents", ScalarTy::Int),
    ]
    .into_iter()
    .map(|(name, ty)| (name.to_string(), ty))
    .collect();
    assert_eq!(source, expected);
    assert_eq!(column_types(&t.twin_spec, &t.dir)?, source);
    let _ = fs::remove_dir_all(&t.dir);
    Ok(())
}

#[test]
fn pipelines_that_check_on_the_source_run_on_the_sqlite_twin() -> TestResult {
    let t = typed_source_and_sqlite_twin("pipelines")?;
    let same_day = "where(days_between(.signup_date, .signup_date) == 0)";
    run_query(&t.source_spec, same_day, &t.dir)?;
    run_query(&t.twin_spec, same_day, &t.dir)?;
    run_query(&t.twin_spec, "where(.amount_cents > 100)", &t.dir)?;
    let _ = fs::remove_dir_all(&t.dir);
    Ok(())
}

#[test]
fn pushed_down_date_filter_on_the_sqlite_twin_matches_an_instant_read() -> TestResult {
    let t = typed_source_and_sqlite_twin("pushdown")?;
    let cutoff = parse_iso_date("2025-01-10").map_err(|e| e.to_string())?;
    let twin = load_instant_source(&t.twin_spec, &t.dir, &InstantLoadOpts::default())?
        .table
        .to_table_val();
    let date_col = twin
        .cols
        .iter()
        .position(|c| c.name == "signup_date")
        .ok_or("twin has no signup_date column")?;
    let late = twin
        .rows
        .iter()
        .filter(|row| {
            matches!(&row.cells[date_col], Val::Date(d) if d.to_i64().is_some_and(|d| d > cutoff))
        })
        .count();
    assert!(
        late > 0 && late < twin.rows.len(),
        "cutoff must split the twin: {late} of {}",
        twin.rows.len()
    );

    let script = t.dir.join("late.dana");
    fs::write(
        &script,
        "module Late\n\nschema Orders\n  order_id: Int\n  signup_date: Date\nend\n\n\
         fn main(db: ReadDB(Main), console: Console) : Int\n\
         \x20 late = db.table(Orders, from: \"orders\") |> where(.signup_date > 2025-01-10)\n\
         \x20 console.print(\"late=#{late.count()}\")\n\x20 0\nend\n",
    )
    .map_err(|e| e.to_string())?;
    let db_arg = format!("Main=sqlite://{}", t.dir.join("twin.sqlite").display());
    let script_arg = script.display().to_string();
    for engine in [
        vec!["run", "--db", &db_arg, &script_arg],
        vec!["run", "--oracle", "--db", &db_arg, &script_arg],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_dana"))
            .args(&engine)
            .output()
            .map_err(|e| e.to_string())?;
        assert!(
            out.status.success(),
            "{engine:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&out.stdout).trim(),
            format!("late={late}"),
            "{engine:?}"
        );
    }
    let _ = fs::remove_dir_all(&t.dir);
    Ok(())
}
