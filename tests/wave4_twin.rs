use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use dana::cli::query::{QueryOutputFormat, QueryRequest, execute_query};
use dana::core::syntax::{ScalarTy, TagSet};
use dana::ffi::sqlite::{SqliteConn, SqliteOpenMode, StepResult};
use dana::formats::crypto::{sha256, to_hex_lower};
use dana::formats::glob::{InstantLoadOpts, load_instant_source};
use dana::formats::time::parse_iso_date;
use dana::formats::twin::{
    ColMarginal, TwinExtractOpts, TwinOutputFormat, TwinProfile, TwinSynthOpts,
    extract_multi_table_profile, synthesize_twin,
};
use dana::oracle::value::{Val, render_public_val};

type TestResult = Result<(), String>;

struct TypedTwin {
    dir: PathBuf,
    source_spec: String,
    twin_spec: String,
}

fn fresh_dir(tag: &str) -> Result<PathBuf, String> {
    let dir = std::env::temp_dir().join(format!("dana_w4_twin_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    Ok(dir)
}

fn profile_of(spec: &str, dir: &Path) -> Result<TwinProfile, String> {
    let loaded = load_instant_source(spec, dir, &InstantLoadOpts::default())?;
    Ok(extract_multi_table_profile(
        &[("orders".to_string(), loaded.table)],
        &TwinExtractOpts::default(),
    ))
}

fn typed_source_and_sqlite_twin(tag: &str) -> Result<TypedTwin, String> {
    let dir = fresh_dir(tag)?;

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

    let profile = profile_of(&source_spec, &dir)?;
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
            with_sources: Vec::new(),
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

fn keyed_source(tag: &str) -> Result<(PathBuf, String), String> {
    let dir = fresh_dir(tag)?;
    let mut csv = String::from("order_id,email,bucket\n");
    for i in 1..=6000 {
        csv.push_str(&format!("{i},real_person_{i}@realcorp.org,{}\n", i % 5000));
    }
    let source = dir.join("orders.csv");
    fs::write(&source, csv).map_err(|e| e.to_string())?;
    Ok((dir, source.display().to_string()))
}

#[test]
fn unique_integer_key_has_no_duplicates_in_the_twin_at_any_row_count() -> TestResult {
    let (dir, source) = keyed_source("unique_key")?;
    for rows in [1000, 6000] {
        let twin = dir.join(format!("twin_{rows}.sqlite"));
        let out = Command::new(env!("CARGO_BIN_EXE_dana"))
            .args(["twin", &source, "--rows", &rows.to_string(), "-o"])
            .arg(&twin)
            .output()
            .map_err(|e| e.to_string())?;
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let table = load_instant_source(
            &format!("{}::orders", twin.display()),
            &dir,
            &InstantLoadOpts::default(),
        )?
        .table
        .to_table_val();
        let keys: HashSet<String> = table
            .rows
            .iter()
            .map(|row| render_public_val(&row.cells[0]))
            .collect();
        assert_eq!(table.cols[0].name, "order_id");
        assert_eq!(
            keys.len(),
            rows,
            "distinct order_id values at --rows {rows}"
        );
    }
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn uniqueness_is_exact_past_4096_rows_and_a_tagged_column_releases_no_value() -> TestResult {
    let (dir, source) = keyed_source("unique_profile")?;
    let profile = profile_of(&source, &dir)?;
    let cols = &profile.tables[0].cols;
    let unique: Vec<(&str, bool)> = cols.iter().map(|c| (c.name.as_str(), c.unique)).collect();
    assert_eq!(
        unique,
        [("order_id", true), ("email", true), ("bucket", false)]
    );
    assert!(!cols[1].tags.is_empty(), "email must be a tagged column");

    let res = synthesize_twin(
        &profile,
        &dir.join("twin.sqlite"),
        &TwinSynthOpts {
            row_override: Some(10),
            ..TwinSynthOpts::default()
        },
    )?;
    for (holder, text) in [
        ("profile", format!("{profile:?}")),
        ("manifest", res.manifest_json),
    ] {
        assert!(
            !text.contains("real_person_"),
            "{holder} holds a real value of the tagged column"
        );
    }
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn typed_fixture_profile_keeps_its_null_rates_quantiles_and_category_weights() -> TestResult {
    let t = typed_source_and_sqlite_twin("baseline")?;
    let profile = profile_of(&t.source_spec, &t.dir)?;
    let cols = &profile.tables[0].cols;
    let null_rates: Vec<f64> = cols.iter().map(|c| c.null_rate).collect();
    assert_eq!(null_rates, [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.25, 0.0]);

    let ColMarginal::Numeric { quantiles, .. } = &cols[8].marginal else {
        return Err(format!("amount_cents: {:?}", cols[8].marginal));
    };
    assert_eq!(
        quantiles,
        &[
            150.0,
            345.0,
            540.0,
            735.0,
            930.0000000000001,
            1125.0,
            1320.0,
            1515.0,
            1710.0000000000002,
            1905.0,
            2100.0
        ]
    );
    let weights = |i: usize| match &cols[i].marginal {
        ColMarginal::Categorical { categories } => categories.clone(),
        _ => Vec::new(),
    };
    assert_eq!(
        weights(6),
        [("East".to_string(), 0.5), ("West".to_string(), 0.5)]
    );
    assert_eq!(weights(7), [("ok".to_string(), 1.0)]);
    let _ = fs::remove_dir_all(&t.dir);
    Ok(())
}

fn file_sha256(path: &Path) -> Result<String, String> {
    fs::read(path)
        .map(|bytes| to_hex_lower(&sha256(&bytes)))
        .map_err(|e| format!("{}: {e}", path.display()))
}

fn sqlite_rows_sha256(db: &Path, table: &str) -> Result<String, String> {
    let conn = SqliteConn::open(&db.display().to_string(), SqliteOpenMode::ReadOnly)
        .map_err(|e| e.to_string())?;
    let mut stmt = conn
        .prepare(&format!("SELECT * FROM \"{table}\" ORDER BY rowid"))
        .map_err(|e| e.to_string())?;
    let mut rows = String::new();
    while stmt.step().map_err(|e| e.to_string())? == StepResult::Row {
        for col in 0..stmt.column_count() {
            let text = stmt.column_text(col).map_err(|e| e.to_string())?;
            rows.push_str(&format!("{:?}:{text}\u{1f}", stmt.column_type(col)));
        }
        rows.push('\n');
    }
    Ok(to_hex_lower(&sha256(rows.as_bytes())))
}

fn orders_twin_digests(profile: &TwinProfile, dir: &Path) -> Result<[String; 3], String> {
    let synth = |format, out: &Path| {
        synthesize_twin(
            profile,
            out,
            &TwinSynthOpts {
                format,
                ..TwinSynthOpts::default()
            },
        )
    };
    synth(TwinOutputFormat::Csv, &dir.join("pinned_csv"))?;
    synth(TwinOutputFormat::Parquet, &dir.join("pinned_parquet"))?;
    synth(TwinOutputFormat::Sqlite, &dir.join("pinned.sqlite"))?;
    Ok([
        file_sha256(&dir.join("pinned_csv/orders.csv"))?,
        file_sha256(&dir.join("pinned_parquet/orders.parquet"))?,
        sqlite_rows_sha256(&dir.join("pinned.sqlite"), "orders")?,
    ])
}

#[test]
fn twin_bytes_and_sqlite_rows_equal_those_recorded_before_chunked_synthesis() -> TestResult {
    let typed = typed_source_and_sqlite_twin("pinned_typed")?;
    assert_eq!(
        orders_twin_digests(&profile_of(&typed.source_spec, &typed.dir)?, &typed.dir)?,
        [
            "66a4deb03205aeb510da7820e3c6db8c7e00b2e86fd27ffc42fa66577298ae33",
            "b818c3675c5b3f483e5c082148a58f8dc36386bb24fb6ee66e716289234a1ed5",
            "dc5c99c9578154aad8b9ecac921003e285dbc4c4a6499cf9459bf35f194a50ae"
        ],
        "40-row fixture with every column type"
    );
    let (keyed_dir, keyed) = keyed_source("pinned_keyed")?;
    assert_eq!(
        orders_twin_digests(&profile_of(&keyed, &keyed_dir)?, &keyed_dir)?,
        [
            "1b7022b9102c6dbe3e869ddc661f06271828ea7906df019c5da73924969bc79d",
            "2751988a3f308fae32e91f3c16c3593e9ac26acf0f9194d0b5127efe9c68a9f1",
            "fe30df3011e217cec875f096d9a537fb87522e099b2bcb3a8f57679fd8366718"
        ],
        "6,000-row fixture, three chunks"
    );
    let _ = fs::remove_dir_all(&typed.dir);
    let _ = fs::remove_dir_all(&keyed_dir);
    Ok(())
}

fn parent_and_child_sources(tag: &str) -> Result<(PathBuf, String, String), String> {
    let dir = fresh_dir(tag)?;
    let mut customers = String::from("id,tier\n");
    for i in 1..=50 {
        let tier = if i % 2 == 0 { "gold" } else { "silver" };
        customers.push_str(&format!("{i},{tier}\n"));
    }
    let mut orders = String::from("order_id,customer_id,amount\n");
    for j in 1..=200 {
        orders.push_str(&format!("{j},{},{}\n", (j - 1) % 50 + 1, 50 + j * 7 % 500));
    }
    let customers_path = dir.join("customers.csv");
    let orders_path = dir.join("orders.csv");
    fs::write(&customers_path, customers).map_err(|e| e.to_string())?;
    fs::write(&orders_path, orders).map_err(|e| e.to_string())?;
    Ok((
        dir,
        customers_path.display().to_string(),
        orders_path.display().to_string(),
    ))
}

fn parent_and_child_profile(dir: &Path, sources: [&str; 2]) -> Result<TwinProfile, String> {
    let mut tables = Vec::new();
    for (name, spec) in ["customers", "orders"].into_iter().zip(sources) {
        let loaded = load_instant_source(spec, dir, &InstantLoadOpts::default())?;
        tables.push((name.to_string(), loaded.table));
    }
    Ok(extract_multi_table_profile(
        &tables,
        &TwinExtractOpts::default(),
    ))
}

fn int_column(spec: &str, dir: &Path, name: &str) -> Result<Vec<i64>, String> {
    let table = load_instant_source(spec, dir, &InstantLoadOpts::default())?
        .table
        .to_table_val();
    let col = table
        .cols
        .iter()
        .position(|c| c.name == name)
        .ok_or_else(|| format!("`{spec}` has no `{name}` column"))?;
    table
        .rows
        .iter()
        .map(|row| match &row.cells[col] {
            Val::Int(n) => n.to_i64().ok_or_else(|| format!("`{name}` out of range")),
            other => Err(format!("`{name}` holds {other:?}")),
        })
        .collect()
}

fn run_twin(args: &[&str]) -> Result<std::process::Output, String> {
    Command::new(env!("CARGO_BIN_EXE_dana"))
        .arg("twin")
        .args(args)
        .output()
        .map_err(|e| e.to_string())
}

fn dir_entries(dir: &Path) -> Result<Vec<String>, String> {
    let mut names = Vec::new();
    for entry in fs::read_dir(dir).map_err(|e| e.to_string())? {
        let entry = entry.map_err(|e| e.to_string())?;
        names.push(entry.file_name().to_string_lossy().into_owned());
    }
    names.sort();
    Ok(names)
}

fn manifest_entry(file: &Path) -> Result<String, String> {
    Ok(format!(
        "{{\"path\":\"{}\",\"sha256\":\"{}\"}}",
        file.display(),
        file_sha256(file)?
    ))
}

#[test]
fn five_thousand_row_twin_spans_three_chunks_and_keeps_every_child_key_in_its_parent() -> TestResult
{
    let (dir, customers, orders) = parent_and_child_sources("three_chunks")?;
    let profile = parent_and_child_profile(&dir, [&customers, &orders])?;
    let twin = dir.join("twin.sqlite");
    let res = synthesize_twin(
        &profile,
        &twin,
        &TwinSynthOpts {
            row_override: Some(5000),
            ..TwinSynthOpts::default()
        },
    )?;
    assert_eq!(
        res.tables,
        [
            ("customers".to_string(), 5000),
            ("orders".to_string(), 5000)
        ]
    );
    let parent_ids: HashSet<i64> =
        int_column(&format!("{}::customers", twin.display()), &dir, "id")?
            .into_iter()
            .collect();
    let child_keys = int_column(&format!("{}::orders", twin.display()), &dir, "customer_id")?;
    assert_eq!((parent_ids.len(), child_keys.len()), (5000, 5000));
    assert!(child_keys.iter().all(|key| parent_ids.contains(key)));
    assert!(
        child_keys.iter().any(|&key| key > 4096),
        "no child key points into the parent's third chunk"
    );
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn manifest_hash_is_the_sha256_of_each_written_file_for_every_format() -> TestResult {
    let (dir, customers, orders) = parent_and_child_sources("manifest_hash")?;
    let profile = parent_and_child_profile(&dir, [&customers, &orders])?;
    for (format, out, files) in [
        (TwinOutputFormat::Sqlite, "twin.sqlite", vec!["twin.sqlite"]),
        (
            TwinOutputFormat::Csv,
            "csv_dir",
            vec!["csv_dir/customers.csv", "csv_dir/orders.csv"],
        ),
        (
            TwinOutputFormat::Parquet,
            "parquet_dir",
            vec![
                "parquet_dir/customers.parquet",
                "parquet_dir/orders.parquet",
            ],
        ),
    ] {
        let res = synthesize_twin(
            &profile,
            &dir.join(out),
            &TwinSynthOpts {
                format,
                row_override: Some(3000),
                ..TwinSynthOpts::default()
            },
        )?;
        let on_disk = fs::read_to_string(&res.manifest_path).map_err(|e| e.to_string())?;
        assert_eq!(on_disk, res.manifest_json, "{format:?}");
        let entries: Vec<String> = files
            .iter()
            .map(|file| manifest_entry(&dir.join(file)))
            .collect::<Result<_, _>>()?;
        assert!(
            on_disk.contains(&format!("\"artifacts\":[{}]", entries.join(","))),
            "{format:?}: {on_disk}"
        );
    }
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn output_path_ending_in_csv_or_parquet_writes_that_one_file() -> TestResult {
    let t = typed_source_and_sqlite_twin("path_format")?;
    let source_names: Vec<String> = column_types(&t.source_spec, &t.dir)?
        .into_iter()
        .map(|(name, _)| name)
        .collect();
    for (file, magic) in [
        ("out.csv", &b"order_id,signup_date,"[..]),
        ("OUT.PARQUET", b"PAR1"),
    ] {
        let twin = t.dir.join(file);
        let twin_spec = twin.display().to_string();
        let out = run_twin(&[&t.source_spec, "-o", &twin_spec])?;
        assert!(
            out.status.success(),
            "{file}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let bytes = fs::read(&twin).map_err(|e| format!("{file}: {e}"))?;
        assert!(
            bytes.starts_with(magic),
            "{file} is not the format it names"
        );
        let twin_names: Vec<String> = column_types(&twin_spec, &t.dir)?
            .into_iter()
            .map(|(name, _)| name)
            .collect();
        assert_eq!(twin_names, source_names, "{file}");
        run_query(&twin_spec, "limit(2)", &t.dir)?;
        let manifest = fs::read_to_string(twin.with_extension("twin-manifest.json"))
            .map_err(|e| format!("{file} manifest: {e}"))?;
        assert!(
            manifest.contains(&manifest_entry(&twin)?),
            "{file}: {manifest}"
        );
    }
    let _ = fs::remove_dir_all(&t.dir);
    Ok(())
}

#[test]
fn refused_or_failed_twin_leaves_nothing_at_the_output_path() -> TestResult {
    let (dir, customers, orders) = parent_and_child_sources("refusal")?;
    let before = dir_entries(&dir)?;
    for file in ["twin.csv", "twin.parquet"] {
        let twin = dir.join(file).display().to_string();
        let out = run_twin(&[&customers, &orders, "-o", &twin])?;
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{file}: {stderr}");
        assert!(
            stderr.contains("--format") && stderr.contains("2 tables"),
            "{file}: {stderr}"
        );
        assert_eq!(dir_entries(&dir)?, before, "{file}");
    }

    let blocked = dir.join("blocked");
    fs::create_dir(&blocked).map_err(|e| e.to_string())?;
    let out = run_twin(&[&customers, &orders, "-o", &blocked.display().to_string()])?;
    assert_eq!(
        out.status.code(),
        Some(1),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        dir_entries(&dir)?,
        ["blocked", "customers.csv", "orders.csv"]
    );
    assert_eq!(dir_entries(&blocked)?, Vec::<String>::new());
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
