use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use dana::cli::query::{QueryOutputFormat, QueryRequest, execute_query};
use dana::core::syntax::{ScalarTy, TagSet};
use dana::ffi::sqlite::{SqliteConn, SqliteOpenMode, StepResult};
use dana::formats::crypto::{sha256, to_hex_lower};
use dana::formats::glob::{InstantLoadOpts, load_instant_source};
use dana::formats::time::{format_iso_date, format_iso_timestamp, parse_iso_date};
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
    extract_multi_table_profile(
        &[("orders".to_string(), loaded.table)],
        &TwinExtractOpts::default(),
    )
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
fn twin_bytes_and_sqlite_rows_for_a_seed_are_pinned() -> TestResult {
    let typed = typed_source_and_sqlite_twin("pinned_typed")?;
    assert_eq!(
        orders_twin_digests(&profile_of(&typed.source_spec, &typed.dir)?, &typed.dir)?,
        [
            "4fac53c31e34170174b8c8c0791503adf350276005ff58ae2d8b98882febfe4f",
            "759693b1c503ab31cd1593dd89e3480769c01da3162724bb467193ce45f52d14",
            "ffa8de9f594a428786ff2fc5c0bf96ddd69dc3734947c3c262e3c571ba5b166a"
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
        orders.push_str(&format!(
            "{j},{},{}\n",
            (j - 1) % 50 + 1,
            50 + (j * 7 % 500) * 20
        ));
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
    extract_multi_table_profile(&tables, &TwinExtractOpts::default())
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

fn text_column(spec: &str, dir: &Path, name: &str) -> Result<Vec<String>, String> {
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
            Val::Text(s) => Ok(s.clone()),
            other => Err(format!("`{name}` holds {other:?}")),
        })
        .collect()
}

fn run_twin_ok(args: &[&str]) -> TestResult {
    let out = run_twin(args)?;
    if out.status.success() {
        Ok(())
    } else {
        Err(format!(
            "dana twin {args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        ))
    }
}

fn coded_customers_and_orders(tag: &str) -> Result<(PathBuf, String, String), String> {
    let dir = fresh_dir(tag)?;
    let mut customers = String::from("code,zip,full_name\n");
    for i in 1..=800 {
        let zip = (i % 769) * 127 + 211;
        customers.push_str(&format!("C-{i:04},{zip:05},Synthetic Person {i}\n"));
    }
    let mut orders = String::from("order_id,code\n");
    for j in 1..=2400 {
        orders.push_str(&format!("{j},C-{:04}\n", j % 800 + 1));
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

fn is_code_key(value: &str) -> bool {
    value.len() == 6 && value.starts_with("C-") && value.bytes().skip(2).all(|b| b.is_ascii_digit())
}

#[test]
fn zip_like_column_keeps_five_digits_and_reads_back_as_text_from_a_csv_twin() -> TestResult {
    let (dir, customers, _) = coded_customers_and_orders("zip")?;
    let twin = dir.join("twin.csv").display().to_string();
    run_twin_ok(&[&customers, "-o", &twin])?;
    let zips = text_column(&twin, &dir, "zip")?;
    assert_eq!(zips.len(), 800);
    assert!(
        zips.iter()
            .all(|zip| zip.len() == 5 && zip.bytes().all(|b| b.is_ascii_digit())),
        "{:?}",
        &zips[..4]
    );
    let distinct: HashSet<&String> = zips.iter().collect();
    assert!(distinct.len() > 700, "{} distinct zips", distinct.len());
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn text_key_keeps_its_shape_stays_distinct_and_every_child_row_points_at_a_parent() -> TestResult {
    let (dir, customers, orders) = coded_customers_and_orders("text_key")?;
    let twin = dir.join("twin.sqlite").display().to_string();
    run_twin_ok(&[
        &customers,
        &orders,
        "--fk",
        "orders.code=customers.code",
        "-o",
        &twin,
    ])?;
    let parents = text_column(&format!("{twin}::customers"), &dir, "code")?;
    let parent_set: HashSet<&String> = parents.iter().collect();
    assert!(
        parents.iter().all(|code| is_code_key(code)),
        "{:?}",
        &parents[..4]
    );
    assert_eq!(parent_set.len(), 800);
    let children = text_column(&format!("{twin}::orders"), &dir, "code")?;
    assert_eq!(children.len(), 2400);
    assert!(children.iter().all(|code| parent_set.contains(code)));
    let referenced: HashSet<&String> = children.iter().collect();
    assert!(
        referenced.len() > 400,
        "{} parents referenced",
        referenced.len()
    );

    let past_capacity = dir.join("past_capacity.sqlite").display().to_string();
    run_twin_ok(&[&customers, "--rows", "3000", "-o", &past_capacity])?;
    let codes = text_column(&format!("{past_capacity}::customers"), &dir, "code")?;
    let distinct: HashSet<&String> = codes.iter().collect();
    assert_eq!(
        (codes.len(), distinct.len()),
        (3000, 3000),
        "`C-0` and three digits hold 999 keys"
    );
    assert!(codes[..999].iter().all(|code| is_code_key(code)));
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

fn rare_shape_source(tag: &str) -> Result<(PathBuf, TwinProfile), String> {
    let dir = fresh_dir(tag)?;
    let mut csv = String::from("ref,email,note\n");
    for i in 1..=63 {
        let reference = if i <= 60 {
            format!("AB-{i:03}")
        } else {
            format!("q#{}", i - 60)
        };
        csv.push_str(&format!(
            "{reference},u{i:03}@corp.example,{}{i}\n",
            "ab".repeat(i)
        ));
    }
    let source = dir.join("orders.csv");
    fs::write(&source, csv).map_err(|e| e.to_string())?;
    let profile = profile_of(&source.display().to_string(), &dir)?;
    Ok((dir, profile))
}

#[test]
fn shape_shared_by_three_rows_is_withheld_and_a_literal_needs_every_value() -> TestResult {
    let (dir, profile) = rare_shape_source("rare_shape")?;
    assert_eq!(
        format!("{:?}", profile.tables[0].cols[0].marginal),
        "TextFormat { templates: [[Literal('A'), Literal('B'), Literal('-'), Literal('0'), \
         Digit, Digit]], cumulative_shares: [1.0] }"
    );
    let twin = dir.join("twin.sqlite");
    synthesize_twin(&profile, &twin, &TwinSynthOpts::default())?;
    let refs = text_column(&format!("{}::orders", twin.display()), &dir, "ref")?;
    assert_eq!(refs.len(), 63);
    for value in &refs {
        assert!(
            value.len() == 6
                && value.starts_with("AB-0")
                && value.bytes().skip(4).all(|b| b.is_ascii_digit()),
            "`{value}` is not shaped like the 60 rows that share a shape"
        );
    }
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn tagged_text_and_free_text_of_many_shapes_take_no_shape() -> TestResult {
    let (dir, profile) = rare_shape_source("no_shape")?;
    let cols = &profile.tables[0].cols;
    assert!(!cols[1].tags.is_empty(), "email must be a tagged column");
    assert!(
        matches!(cols[1].marginal, ColMarginal::SyntheticSensitive { .. }),
        "{:?}",
        cols[1].marginal
    );
    let printed = format!("{profile:?}");
    assert!(
        !printed.contains("corp") && !printed.contains('@'),
        "profile holds text of the tagged column"
    );
    assert_eq!(
        format!("{:?}", cols[2].marginal),
        "Categorical { categories: [(\"synthetic_note_value\", 1.0)] }"
    );
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn twin_policy_checks_the_manifest_and_every_bundle_member_before_writing() -> TestResult {
    let dir = fresh_dir("export_policy")?;
    let write = |name: &str, body: &str| fs::write(dir.join(name), body).map_err(|e| e.to_string());
    write("orders.csv", "id,item\n1,a\n2,b\n")?;
    write("customers.csv", "id,name\n1,a\n2,b\n")?;
    let twin = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_dana"))
            .current_dir(&dir)
            .arg("twin")
            .args(args)
            .output()
            .map_err(|e| e.to_string())
    };
    let denied = |args: &[&str]| -> TestResult {
        let out = twin(args)?;
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && stderr.contains("denied"),
            "{stderr}"
        );
        Ok(())
    };

    write(
        "dana.policy",
        "version 1\nallow export \"output.csv\" tags []\n",
    )?;
    denied(&["orders.csv", "--out", "output.csv"])?;
    assert!(!dir.join("output.csv").exists() && !dir.join("output.twin-manifest.json").exists());

    write(
        "dana.policy",
        "version 1\nallow export \"bundle/orders.csv\" tags []\nallow export \"bundle/twin-manifest.json\" tags []\n",
    )?;
    denied(&[
        "orders.csv",
        "customers.csv",
        "--format",
        "csv",
        "--out",
        "bundle",
    ])?;
    assert!(!dir.join("bundle").exists());

    write(
        "dana.policy",
        "version 1\nallow export \"allowed/\" tags []\n",
    )?;
    let traversal = twin(&["orders.csv", "--out", "allowed/../escape.csv"])?;
    assert!(!traversal.status.success());
    assert!(!dir.join("allowed").exists() && !dir.join("escape.csv").exists());
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let outside = fresh_dir("export_outside")?;
        fs::create_dir(dir.join("allowed")).map_err(|e| e.to_string())?;
        symlink(&outside, dir.join("allowed/link")).map_err(|e| e.to_string())?;
        denied(&["orders.csv", "--out", "allowed/link/uncreated/escape.csv"])?;
        assert!(!outside.join("uncreated").exists());
        // Resolve parent symlinks even when their target stays inside cwd.
        fs::create_dir(dir.join("unlisted")).map_err(|e| e.to_string())?;
        symlink("../unlisted", dir.join("allowed/internal")).map_err(|e| e.to_string())?;
        denied(&["orders.csv", "--out", "allowed/internal/escape.csv"])?;
        assert!(!dir.join("unlisted/escape.csv").exists());
        fs::create_dir(dir.join("allowed/real")).map_err(|e| e.to_string())?;
        symlink("real", dir.join("allowed/alias")).map_err(|e| e.to_string())?;
        let out = twin(&["orders.csv", "--out", "allowed/alias/ok.csv"])?;
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(dir.join("allowed/real/ok.csv").is_file());
        let _ = fs::remove_dir_all(outside);
    }

    // An exact rule for each artifact (without an exact rule for the directory) is enough.
    write(
        "dana.policy",
        "version 1\nallow export \"bundle/orders.csv\" tags []\nallow export \"bundle/customers.csv\" tags []\nallow export \"bundle/twin-manifest.json\" tags []\n",
    )?;
    let out = twin(&[
        "orders.csv",
        "customers.csv",
        "--format",
        "csv",
        "--out",
        "bundle",
    ])?;
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = fs::remove_dir_all(dir);
    Ok(())
}

#[cfg(unix)]
#[test]
fn twin_staging_keeps_existing_modes_preserves_old_partial_names_and_cleans_up() -> TestResult {
    use std::os::unix::fs::{PermissionsExt, symlink};

    let dir = fresh_dir("private_staging")?;
    let io = |e: std::io::Error| e.to_string();
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o755)).map_err(io)?;
    fs::write(dir.join("source.csv"), "id,item\n1,a\n2,b\n").map_err(io)?;
    fs::write(dir.join("sentinel"), b"leave me alone").map_err(io)?;
    let profile = profile_of("source.csv", &dir)?;
    let mode =
        |path: &Path| Ok::<_, String>(fs::metadata(path).map_err(io)?.permissions().mode() & 0o777);
    for (format, filename) in [
        (TwinOutputFormat::Sqlite, "test.sqlite"),
        (TwinOutputFormat::Csv, "test.csv"),
        (TwinOutputFormat::Parquet, "test.parquet"),
    ] {
        let old_partial = dir.join(format!("{filename}.partial"));
        symlink(dir.join("sentinel"), &old_partial).map_err(io)?;
        let out = dir.join(filename);
        let result = synthesize_twin(
            &profile,
            &out,
            &TwinSynthOpts {
                format,
                single_file: true,
                ..TwinSynthOpts::default()
            },
        )?;
        assert_eq!(mode(&out)?, 0o600);
        assert_eq!(mode(&result.manifest_path)?, 0o600);
        assert!(fs::symlink_metadata(old_partial).map_err(io)?.is_symlink());
        assert_eq!(
            fs::read(dir.join("sentinel")).map_err(io)?,
            b"leave me alone"
        );
    }

    let csv_bundle = TwinSynthOpts {
        format: TwinOutputFormat::Csv,
        ..TwinSynthOpts::default()
    };
    synthesize_twin(&profile, &dir, &csv_bundle)?;
    assert_eq!(mode(&dir)?, 0o755);
    let nested = dir.join("parent/child");
    synthesize_twin(&profile, &nested, &csv_bundle)?;
    assert_eq!(mode(&dir.join("parent"))?, 0o700);
    assert_eq!(mode(&nested)?, 0o700);

    let mut invalid = profile;
    invalid.tables[0].cols[1].name = invalid.tables[0].cols[0].name.clone();
    let failed = dir.join("invalid.sqlite");
    assert!(synthesize_twin(&invalid, &failed, &TwinSynthOpts::default()).is_err());
    assert!(!failed.exists() && !failed.with_extension("twin-manifest.json").exists());
    assert!(
        fs::read_dir(&dir)
            .map_err(io)?
            .flatten()
            .all(|e| !e.file_name().to_string_lossy().starts_with(".dana-twin-"))
    );
    let _ = fs::remove_dir_all(dir);
    Ok(())
}

#[test]
fn twin_rejects_unsafe_bundle_names_and_destination_collisions() -> TestResult {
    let dir = fresh_dir("bundle_names")?;
    let source = dir.join("source.csv");
    fs::write(&source, "id,item\n1,a\n2,b\n").map_err(|e| e.to_string())?;
    let profile = profile_of("source.csv", &dir)?;
    let out = dir.join("bundle");
    let opts = TwinSynthOpts {
        format: TwinOutputFormat::Csv,
        ..TwinSynthOpts::default()
    };
    for name in [
        "",
        ".",
        "..",
        "../escape",
        "foo/bar",
        r"foo\bar",
        "foo\0bar",
    ] {
        let mut profile = profile.clone();
        profile.tables[0].name = name.to_string();
        assert!(synthesize_twin(&profile, &out, &opts).is_err(), "{name:?}");
        assert!(!out.exists());
    }
    let mut duplicates = profile.clone();
    duplicates.tables.push(duplicates.tables[0].clone());
    assert!(synthesize_twin(&duplicates, &out, &opts).is_err());
    duplicates.tables[1].name = "Orders".to_string();
    assert!(synthesize_twin(&duplicates, &out, &opts).is_err());
    assert!(!out.exists());
    let _ = fs::remove_dir_all(dir);
    Ok(())
}

#[test]
fn twin_numeric_noise_rejects_unrepresentable_scales_and_extreme_floats() -> TestResult {
    let dir = fresh_dir("noise_overflow")?;
    let source = dir.join("source.csv");
    fs::write(
        &source,
        "metric\n-1.7976931348623157e308\n1.7976931348623157e308\n",
    )
    .map_err(|e| e.to_string())?;
    let table = load_instant_source("source.csv", &dir, &InstantLoadOpts::default())?.table;
    assert_eq!(table.cols[0].ty, ScalarTy::Float);
    let err = extract_multi_table_profile(
        &[("extreme".to_string(), table)],
        &TwinExtractOpts {
            epsilon: Some(1.0),
            ..TwinExtractOpts::default()
        },
    )
    .expect_err("extreme finite values must fail cleanly instead of overflowing");
    assert!(err.contains("supported finite range"), "{err}");

    fs::write(&source, "metric\n1.25e1\n2.5e1\n").map_err(|e| e.to_string())?;
    for epsilon in [1e-320, f64::MAX] {
        let out = Command::new(env!("CARGO_BIN_EXE_dana"))
            .current_dir(&dir)
            .args(["twin", "source.csv", "--out", "output.csv"])
            .arg(format!("--epsilon={epsilon:e}"))
            .output()
            .map_err(|e| e.to_string())?;
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{err}");
        assert!(
            err.contains("supported") && !err.contains("panicked"),
            "{err}"
        );
        assert!(!dir.join("output.csv").exists());
    }
    let _ = fs::remove_dir_all(dir);
    Ok(())
}

#[test]
fn epsilon_keeps_noisy_temporal_bounds_ordered_and_serializable() -> TestResult {
    let dir = fresh_dir("temporal_noise")?;
    let (first_day, first_instant) = (18_000_i64, 1_700_000_000_000_000_i64);
    let mut csv = String::from("event_id,happened_on,logged_at\n");
    for i in 0..40 {
        csv.push_str(&format!(
            "{i},{},{}\n",
            format_iso_date(first_day + i * 50),
            format_iso_timestamp(first_instant + i * 86_400_000_000)
        ));
    }
    let source = dir.join("events.csv");
    fs::write(&source, csv).map_err(|e| e.to_string())?;
    let table = load_instant_source(
        &source.display().to_string(),
        &dir,
        &InstantLoadOpts::default(),
    )?
    .table;
    let bounds = |epsilon| {
        let profile = extract_multi_table_profile(
            &[("events".to_string(), table.clone())],
            &TwinExtractOpts {
                epsilon,
                ..TwinExtractOpts::default()
            },
        )?;
        let of = |col: usize| match profile.tables[0].cols[col].marginal {
            ColMarginal::Temporal {
                min_val, max_val, ..
            } => Ok((min_val, max_val)),
            ref other => Err(format!("column {col}: {other:?}")),
        };
        Ok::<_, String>([of(1)?, of(2)?])
    };
    let exact = [
        (first_day, first_day + 39 * 50),
        (first_instant, first_instant + 39 * 86_400_000_000),
    ];
    assert_eq!(bounds(None)?, exact);
    // Use large noise to exercise crossing and clipping of the two independent
    // draws. Exact extrema are valid outcomes; no test should exclude them.
    let first_iso_day = dana::formats::time::days_from_civil(0, 1, 1);
    let after_last_iso_day = dana::formats::time::days_from_civil(9999, 12, 31) + 1;
    let day_us = 86_400_000_000;
    let mut moved = false;
    for _ in 0..8 {
        let [date, timestamp] = bounds(Some(1e-10))?;
        moved |= [date, timestamp] != exact;
        assert!(first_iso_day <= date.0 && date.0 <= date.1 && date.1 < after_last_iso_day);
        assert!(
            first_iso_day * day_us <= timestamp.0
                && timestamp.0 <= timestamp.1
                && timestamp.1 < after_last_iso_day * day_us
        );
    }
    assert!(
        moved,
        "repeated high-noise extractions stayed at the exact bounds"
    );
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn tagged_value_equal_to_a_source_value_is_regenerated_and_the_manifest_reports_the_check()
-> TestResult {
    let (dir, customers, _) = coded_customers_and_orders("collision")?;
    let twin = dir.join("twin.csv");
    let twin_spec = twin.display().to_string();
    run_twin_ok(&[&customers, "-o", &twin_spec])?;
    let source_names: HashSet<String> =
        (1..=800).map(|i| format!("Synthetic Person {i}")).collect();
    let names = text_column(&twin_spec, &dir, "full_name")?;
    assert_eq!(names.len(), 800);
    assert_eq!(
        names
            .iter()
            .filter(|name| source_names.contains(*name))
            .count(),
        0,
        "twin rows that hold a `full_name` of the source"
    );
    let manifest =
        fs::read_to_string(twin.with_extension("twin-manifest.json")).map_err(|e| e.to_string())?;
    assert!(
        manifest.contains("\"zero_real_sensitive_records\":true"),
        "{manifest}"
    );

    let mut phones = String::from("phone\n");
    for line in 1000..=9999 {
        phones.push_str(&format!("+1-555-010-{line}\n"));
    }
    let every_phone = dir.join("phones.csv");
    fs::write(&every_phone, phones).map_err(|e| e.to_string())?;
    let saturated = dir.join("saturated.csv");
    let saturated_spec = saturated.display().to_string();
    run_twin_ok(&[
        &every_phone.display().to_string(),
        "--rows",
        "20",
        "-o",
        &saturated_spec,
    ])?;
    let manifest = fs::read_to_string(saturated.with_extension("twin-manifest.json"))
        .map_err(|e| e.to_string())?;
    assert!(
        manifest.contains("\"zero_real_sensitive_records\":false"),
        "the source holds every phone value the generator can produce: {manifest}"
    );
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn released_value_with_a_comma_or_a_leading_equals_sign_is_safe_in_a_csv_twin() -> TestResult {
    let dir = fresh_dir("csv_safety")?;
    let mut csv = String::from("id,label\n");
    for i in 1..=18 {
        let label = ["\"red, large\"", "=1+1", "plain"][i % 3];
        csv.push_str(&format!("{i},{label}\n"));
    }
    let source = dir.join("orders.csv");
    fs::write(&source, csv).map_err(|e| e.to_string())?;
    let twin = dir.join("twin.csv").display().to_string();
    run_twin_ok(&[&source.display().to_string(), "-o", &twin])?;
    let labels = text_column(&twin, &dir, "label")?;
    assert_eq!(labels.len(), 18);
    let distinct: HashSet<&str> = labels.iter().map(String::as_str).collect();
    assert_eq!(distinct, HashSet::from(["red, large", "'=1+1", "plain"]));
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn same_seed_gives_identical_csv_twin_bytes_and_another_seed_does_not() -> TestResult {
    let (dir, customers, orders) = coded_customers_and_orders("determinism")?;
    let synth = |out: &str, seed: &str| {
        let out_dir = dir.join(out);
        run_twin_ok(&[
            &customers,
            &orders,
            "--fk",
            "orders.code=customers.code",
            "--format",
            "csv",
            "--seed",
            seed,
            "-o",
            &out_dir.display().to_string(),
        ])?;
        let read = |file: &str| fs::read(out_dir.join(file)).map_err(|e| format!("{file}: {e}"));
        Ok::<_, String>([read("customers.csv")?, read("orders.csv")?])
    };
    let first = synth("first", "7")?;
    assert!(first == synth("again", "7")?, "seed 7 gave different bytes");
    assert!(
        first != synth("other", "8")?,
        "seeds 7 and 8 gave equal bytes"
    );
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

const CUSTOMER_KEY: [&str; 2] = ["--fk", "orders.customer_id=customers.customer_id"];

fn cells(spec: &str, dir: &Path, name: &str) -> Result<Vec<Option<String>>, String> {
    let table = load_instant_source(spec, dir, &InstantLoadOpts::default())?
        .table
        .to_table_val();
    let col = table
        .cols
        .iter()
        .position(|c| c.name == name)
        .ok_or_else(|| format!("`{spec}` has no `{name}` column"))?;
    Ok(table
        .rows
        .iter()
        .map(|row| match &row.cells[col] {
            Val::OptNone => None,
            Val::OptSome(inner) => Some(render_public_val(inner)),
            other => Some(render_public_val(other)),
        })
        .collect())
}

fn parent_row_of_each_order(
    customers: &str,
    orders: &str,
    dir: &Path,
) -> Result<Vec<Option<usize>>, String> {
    let ids = cells(customers, dir, "customer_id")?;
    let row_of: std::collections::HashMap<&Option<String>, usize> =
        ids.iter().enumerate().map(|(row, id)| (id, row)).collect();
    Ok(cells(orders, dir, "customer_id")?
        .iter()
        .map(|key| row_of.get(key).copied())
        .collect())
}

fn mirrored_customers_and_orders(tag: &str) -> Result<(PathBuf, String, String), String> {
    const REGIONS: [&str; 4] = ["East", "West", "North", "South"];
    const TIERS: [&str; 2] = ["gold", "silver"];
    let dir = fresh_dir(tag)?;
    let email = |c: usize| {
        if c.is_multiple_of(10) {
            String::new()
        } else {
            format!("real_person_{c}@realcorp.org")
        }
    };
    let mut customers = String::from("customer_id,full_name,email,region,tier\n");
    for c in 1..=300 {
        customers.push_str(&format!(
            "{c},Real Name {c},{},{},{}\n",
            email(c),
            REGIONS[c % 4],
            TIERS[c % 2]
        ));
    }
    let mut orders = String::from("order_id,customer_id,full_name,email,region,tier\n");
    for j in 0..1200 {
        let c = j % 300 + 1;
        let full_name = if c == 150 {
            "Synthetic Person 7".to_string()
        } else {
            format!("Real Name {c}")
        };
        let region = REGIONS[(c + usize::from(j % 200 == 7)) % 4];
        let tier = TIERS[(c + usize::from(c.is_multiple_of(20))) % 2];
        orders.push_str(&format!(
            "{},{c},{full_name},{},{region},{tier}\n",
            j + 1,
            email(c)
        ));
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

#[test]
fn child_column_its_key_determines_carries_the_value_of_the_parent_row_and_others_do_not()
-> TestResult {
    let (dir, customers, orders) = mirrored_customers_and_orders("mirror")?;
    let twin = dir.join("twin.sqlite").display().to_string();
    run_twin_ok(&[
        &customers,
        &orders,
        CUSTOMER_KEY[0],
        CUSTOMER_KEY[1],
        "-o",
        &twin,
    ])?;
    let (twin_customers, twin_orders) = (format!("{twin}::customers"), format!("{twin}::orders"));
    let parents = parent_row_of_each_order(&twin_customers, &twin_orders, &dir)?;
    let differing = |name: &str| {
        let parent = cells(&twin_customers, &dir, name)?;
        let child = cells(&twin_orders, &dir, name)?;
        Ok::<_, String>(
            child
                .iter()
                .zip(&parents)
                .filter(|(value, row)| row.map(|row| &parent[row]) != Some(*value))
                .count(),
        )
    };
    assert_eq!(parents.len(), 1200);
    assert_eq!(
        differing("email")?,
        0,
        "orders whose email is not the email of the customer their key points at"
    );
    let null_emails = cells(&twin_orders, &dir, "email")?
        .iter()
        .filter(|email| email.is_none())
        .count();
    assert!(
        null_emails > 0,
        "no order points at a customer with a null email"
    );
    assert!(
        differing("region")? > 0,
        "one customer has two regions in `orders`, so the key does not determine `region`"
    );
    assert!(
        differing("tier")? > 0,
        "`tier` matches the parent on 95% of joined rows, below 99%"
    );
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn order_with_a_dangling_key_gets_an_email_of_its_own() -> TestResult {
    let dir = fresh_dir("dangling")?;
    let mut customers = String::from("customer_id,email\n");
    for key in 1001..=1100 {
        customers.push_str(&format!("{key},real_person_{key}@realcorp.org\n"));
    }
    let mut orders = String::from("order_id,customer_id,email\n");
    for j in 0..500 {
        let (key, who) = if j % 5 == 4 {
            (2001 + j % 50, "orphan")
        } else {
            (1001 + j % 100, "person")
        };
        orders.push_str(&format!("{},{key},real_{who}_{key}@realcorp.org\n", j + 1));
    }
    let customers_path = dir.join("customers.csv").display().to_string();
    let orders_path = dir.join("orders.csv").display().to_string();
    fs::write(&customers_path, customers).map_err(|e| e.to_string())?;
    fs::write(&orders_path, orders).map_err(|e| e.to_string())?;
    let twin = dir.join("twin.sqlite").display().to_string();
    run_twin_ok(&[
        &customers_path,
        &orders_path,
        CUSTOMER_KEY[0],
        CUSTOMER_KEY[1],
        "-o",
        &twin,
    ])?;
    let (twin_customers, twin_orders) = (format!("{twin}::customers"), format!("{twin}::orders"));
    let parent_emails = cells(&twin_customers, &dir, "email")?;
    let order_emails = cells(&twin_orders, &dir, "email")?;
    let parents = parent_row_of_each_order(&twin_customers, &twin_orders, &dir)?;
    let (mut joined, mut dangling) = (0, 0);
    for (email, parent) in order_emails.iter().zip(parents) {
        if let Some(row) = parent {
            joined += 1;
            assert_eq!(
                email, &parent_emails[row],
                "order joined to customer row {row}"
            );
        } else {
            dangling += 1;
            assert!(
                !parent_emails.contains(email),
                "an order with no customer holds a customer's email {email:?}"
            );
        }
    }
    assert!(
        joined > 300 && dangling > 50,
        "one order in five has a dangling key in the source: {joined} joined, {dangling} dangling"
    );
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn twin_with_an_inherited_column_holds_no_real_tagged_value_and_a_seed_fixes_its_bytes()
-> TestResult {
    let (dir, customers, orders) = mirrored_customers_and_orders("mirror_bytes")?;
    let synth = |out: &str| {
        let out_dir = dir.join(out);
        run_twin_ok(&[
            &customers,
            &orders,
            CUSTOMER_KEY[0],
            CUSTOMER_KEY[1],
            "--format",
            "csv",
            "-o",
            &out_dir.display().to_string(),
        ])?;
        let read = |file: &str| fs::read(out_dir.join(file)).map_err(|e| format!("{file}: {e}"));
        Ok::<_, String>([
            read("customers.csv")?,
            read("orders.csv")?,
            read("twin-manifest.json")?,
        ])
    };
    let first = synth("first")?;
    let again = synth("again")?;
    assert!(
        first[..2] == again[..2],
        "the same seed gave different bytes"
    );
    for bytes in &first {
        let text = String::from_utf8_lossy(bytes);
        assert!(
            !text.contains("realcorp") && !text.contains("Real Name"),
            "a real email or name is in the twin"
        );
    }
    assert!(
        String::from_utf8_lossy(&first[2]).contains("\"zero_real_sensitive_records\":true"),
        "{}",
        String::from_utf8_lossy(&first[2])
    );

    let twin_orders = dir.join("first/orders.csv").display().to_string();
    let keys = cells(&twin_orders, &dir, "customer_id")?;
    let names = cells(&twin_orders, &dir, "full_name")?;
    let taken = Some("Synthetic Person 7".to_string());
    assert!(
        keys.contains(&Some("7".to_string())),
        "no order points at the customer whose generated name is a `full_name` of `orders`"
    );
    assert!(
        !names.contains(&taken),
        "an inherited name equal to a source `full_name` of `orders` was not regenerated"
    );
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
