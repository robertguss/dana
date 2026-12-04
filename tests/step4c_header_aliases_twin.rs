#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

type TestResult = Result<(), Box<dyn std::error::Error>>;

struct Workspace(PathBuf);

impl Workspace {
    fn new(name: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!("dana_step4c_{name}_{}", std::process::id()));
        fs::create_dir_all(&path)?;
        Ok(Self(path))
    }

    fn put(&self, name: &str, content: &str) -> std::io::Result<()> {
        fs::write(self.0.join(name), content)
    }

    fn run(&self, args: &[&str]) -> std::io::Result<Output> {
        Command::new(env!("CARGO_BIN_EXE_dana"))
            .current_dir(&self.0)
            .args(args)
            .output()
    }
}

impl Drop for Workspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn success(output: Output) -> String {
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("Dana writes UTF-8")
}

#[test]
fn aliased_reads_keep_canonical_column_names_and_constraints() -> TestResult {
    let dir = Workspace::new("typed")?;
    dir.put(
        "in.csv",
        "Cost,Order ID,Private Value\n5,7,secret-one\n-1,8,secret-two\n",
    )?;
    dir.put(
        "in.tsv",
        "Order ID\tCost\tPrivate Value\n7\t5\tsecret-one\n8\t-1\tsecret-two\n",
    )?;
    dir.put(
        "in.jsonl",
        "{\"Order ID\":7,\"Cost\":5,\"Private Value\":\"secret-one\"}\n{\"Order ID\":8,\"Cost\":-1,\"Private Value\":\"secret-two\"}\n",
    )?;
    dir.put(
        "typed.dana",
        r##"module Typed

schema Rows
  id: Int from "Order ID"
  amount: Int from "Cost" where . > 0
  private_value: Text from "Private Value" [pii]
  key .id
end

fn main(files: ReadFiles, console: Console) : Int
  (csv, bad_csv) = try files.read_csv("in.csv", as: Rows)
  (tsv, bad_tsv) = try files.read_csv("in.tsv", as: Rows)
  (jsonl, bad_jsonl) = try files.read_jsonl("in.jsonl", as: Rows)
  console.print("#{csv.sum(.id)} #{tsv.sum(.amount)} #{jsonl.sum(.id)}")
  console.print_table(bad_csv |> select(.column, .error_kind))
  console.print_table(bad_tsv |> select(.column, .error_kind))
  console.print_table(bad_jsonl |> select(.column, .error_kind))
  0
end
"##,
    )?;
    let check = success(dir.run(&["check", "typed.dana"])?);
    assert!(check.contains("core-v1.0-lean-verified"));
    for args in [
        &["run", "typed.dana"][..],
        &["run", "--oracle", "typed.dana"][..],
    ] {
        let output = success(dir.run(args)?);
        assert!(output.contains("7 5 7"), "{output}");
        assert_eq!(output.matches("ConstraintFailed").count(), 3, "{output}");
        assert_eq!(output.matches("amount").count(), 3, "{output}");
        assert!(!output.contains("secret-"), "{output}");
    }
    let source = fs::read_to_string(dir.0.join("typed.dana"))?;
    dir.put(
        "unsafe_output.dana",
        &source.replace(
            "select(.column, .error_kind)",
            "select(.raw_value, .raw_line)",
        ),
    )?;
    let blocked = dir.run(&["check", "unsafe_output.dana"])?;
    assert!(!blocked.status.success());
    assert!(String::from_utf8_lossy(&blocked.stderr).contains("E0202"));
    Ok(())
}

#[test]
fn empty_and_colliding_source_headers_fail_compilation() -> TestResult {
    let dir = Workspace::new("invalid")?;
    for (field, expected) in [
        (r#"a: Int from """#, "empty source header"),
        (r#"a: Int from "b""#, "duplicate source header"),
    ] {
        dir.put(
            "invalid.dana",
            &format!("module Invalid\n\nschema Rows\n  {field}\n  b: Int\nend\n"),
        )?;
        let output = dir.run(&["check", "invalid.dana"])?;
        assert!(!output.status.success());
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains(expected), "{stderr}");
    }
    Ok(())
}

#[test]
fn twin_preserves_unique_integer_measure_range_across_batches() -> TestResult {
    let dir = Workspace::new("twin")?;
    let mut csv = String::from("order_key,row_number,amount_cents\n");
    for n in 0..3000 {
        use std::fmt::Write as _;
        writeln!(csv, "{},{},{}", 9010 + n * 3, n + 1, 90000 + n * 25)?;
    }
    dir.put("in.csv", &csv)?;
    success(dir.run(&[
        "twin", "in.csv", "--format", "csv", "--out", "out", "--seed", "42",
    ])?);
    let text = fs::read_to_string(dir.0.join("out/in.csv"))?;
    let mut amounts = HashSet::new();
    for (idx, row) in text.lines().skip(1).enumerate() {
        let nums = row
            .split(',')
            .map(str::parse::<i64>)
            .collect::<Result<Vec<_>, _>>()?;
        assert_eq!(nums[0], idx as i64 + 1);
        assert_eq!(nums[1], idx as i64 + 1);
        assert!((90000..=164975).contains(&nums[2]), "{row}");
        assert!(amounts.insert(nums[2]), "duplicate measure {}", nums[2]);
    }
    assert_eq!(amounts.len(), 3000);
    Ok(())
}

#[test]
fn binary_readers_use_the_selected_schema_and_keep_canonical_output() -> TestResult {
    use dana::core::syntax::{AggKind, ColSpec, ScalarTy, TagSet};
    use dana::formats::arrow_ipc::{ArrowCompression, ArrowFraming, write_arrow_bytes};
    use dana::formats::parquet::{ParquetCompression, write_parquet_bytes};
    use dana::formats::xlsx::write_xlsx_sheets;
    use dana::oracle::value::{TableRow, TableVal, Val};
    use dana::vm::ops::VmTable;

    let dir = Workspace::new("binary")?;
    let table = TableVal {
        cols: ["Order ID", " Cost "]
            .map(|name| ColSpec {
                name: name.to_string(),
                ty: ScalarTy::Int,
                tags: TagSet::empty(),
                bucketed: false,
                agg_kind: AggKind::Raw,
            })
            .into(),
        rows: vec![TableRow {
            cells: vec![Val::Int(7.into()), Val::Int(5.into())],
            group_meta: None,
        }],
    };
    fs::write(
        dir.0.join("in.parquet"),
        write_parquet_bytes(&table, ParquetCompression::Zstd)?,
    )?;
    fs::write(
        dir.0.join("in.xlsx"),
        write_xlsx_sheets(&[("Orders".to_string(), table.clone())])?,
    )?;
    let vm = VmTable::from_table_val(&table, 2048);
    for (path, framing) in [
        ("file.arrow", ArrowFraming::File),
        ("stream.arrow", ArrowFraming::Stream),
    ] {
        fs::write(
            dir.0.join(path),
            write_arrow_bytes(&vm, framing, ArrowCompression::Uncompressed)?,
        )?;
    }
    dir.put(
        "binary.dana",
        r##"module Binary

schema OrderNo
  value: Int from "Order ID" where . == 7
end

schema Cost
  value: Int from " Cost " where . == 5
end

schema RejectCost
  value: Int from " Cost " where . == 7
end

fn main(files: ReadFiles, console: Console) : Int
  orders = try files.read_parquet("in.parquet", as: OrderNo)
  costs = try files.read_parquet("in.parquet", as: Cost)
  arrow_file = try files.read_arrow("file.arrow", as: Cost)
  arrow_stream = try files.read_arrow("stream.arrow", as: OrderNo)
  (xlsx, bad) = try files.read_xlsx("in.xlsx", sheet: "Orders", as: Cost)
  console.print("#{orders.sum(.value)} #{costs.sum(.value)} #{arrow_file.sum(.value)} #{arrow_stream.sum(.value)} #{xlsx.sum(.value)} #{bad.count()}")
  0
end
"##,
    )?;
    let check = success(dir.run(&["check", "binary.dana"])?);
    assert!(check.contains("core-v1.0-lean-verified"));
    for args in [
        &["run", "binary.dana"][..],
        &["run", "--oracle", "binary.dana"][..],
    ] {
        let output = success(dir.run(args)?);
        assert_eq!(output.trim(), "7 5 5 7 5 0");
    }

    let source = fs::read_to_string(dir.0.join("binary.dana"))?;
    for line in [
        "costs = try files.read_parquet(\"in.parquet\", as: Cost)",
        "arrow_file = try files.read_arrow(\"file.arrow\", as: Cost)",
    ] {
        let rejected = line.replace("as: Cost", "as: RejectCost");
        dir.put("rejected.dana", &source.replace(line, &rejected))?;
        for args in [
            &["run", "rejected.dana"][..],
            &["run", "--oracle", "rejected.dana"][..],
        ] {
            let output = dir.run(args)?;
            assert!(!output.status.success());
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(stderr.contains("column `value` failed schema"), "{stderr}");
        }
    }

    let code = dir.run(&["q", "in.parquet", "--graduate", "graduated.dana"])?;
    success(code);
    let script = fs::read_to_string(dir.0.join("graduated.dana"))?;
    assert!(
        script.contains(r#"order_id: Int from "Order ID""#),
        "{script}"
    );
    success(dir.run(&["test", "graduated.dana"])?);
    success(dir.run(&["run", "graduated.dana"])?);

    success(dir.run(&["q", "in.xlsx", "--graduate", "xlsx_graduated.dana"])?);
    let script = fs::read_to_string(dir.0.join("xlsx_graduated.dana"))?;
    assert!(script.contains(r#"cost: Int from " Cost ""#), "{script}");
    success(dir.run(&["run", "xlsx_graduated.dana"])?);
    Ok(())
}

#[test]
fn json_response_alias_is_a_literal_key_and_fields_can_override_it() -> TestResult {
    let dir = Workspace::new("response")?;
    dir.put(
        "response.dana",
        r#"module Response
use Https

schema Rows
  value: Int from "raw.value" where . > 0
  label: Text from "Raw Label"
end

test "source aliases and explicit field paths"
  api = Https.fake("example.com", responses: {
    "https://example.com/test": "{\"rows\":[{\"raw.value\":1,\"nested\":{\"value\":5},\"Raw Label\":\"a\"}]}"
  })
  resp = try api.get_json("https://example.com/test")
  (literal, bad) = resp.parse_table("rows", as: Rows)
  assert literal.sum(.value) == 1
  assert literal.first!.label == "a"
  assert bad.empty?
  (mapped, bad_mapped) = resp.parse_table("rows", as: Rows, fields: {"value": "nested.value"})
  assert mapped.sum(.value) == 5
  assert mapped.first!.label == "a"
  assert bad_mapped.empty?
end
"#,
    )?;
    for args in [
        &["test", "response.dana"][..],
        &["test", "--oracle", "response.dana"][..],
    ] {
        success(dir.run(args)?);
    }
    Ok(())
}

#[test]
fn twin_uses_database_and_lock_keys_even_with_measure_like_names() -> TestResult {
    use dana::ffi::sqlite::{SqliteConn, SqliteOpenMode};
    let dir = Workspace::new("db_keys")?;
    let db_path = dir.0.join("in.sqlite");
    let conn = SqliteConn::open(
        db_path.to_str().ok_or("non-UTF-8 database path")?,
        SqliteOpenMode::ReadWriteCreate,
    )?;
    conn.execute_batch(
        "CREATE TABLE inventory (serial INTEGER PRIMARY KEY, item INTEGER NOT NULL UNIQUE,
            catalog INTEGER NOT NULL, price INTEGER NOT NULL);
         INSERT INTO inventory VALUES (4000,7000,8000,10000), (4001,7001,8001,10001), (4002,7002,8002,10002);",
    )?;
    drop(conn);
    dir.put(
        "schema.lock",
        "version 1\ndb Main dialect sqlite\n  table inventory\n    col catalog: Int pk\n  end\nend\n",
    )?;
    success(dir.run(&[
        "twin",
        "in.sqlite::inventory",
        "--format",
        "csv",
        "--out",
        "out",
        "--seed",
        "42",
    ])?);
    let text = fs::read_to_string(dir.0.join("out/inventory.csv"))?;
    for (i, row) in text.lines().skip(1).enumerate() {
        let fields = row
            .split(',')
            .map(str::parse::<i64>)
            .collect::<Result<Vec<_>, _>>()?;
        assert_eq!(fields[..3], [i as i64 + 1; 3], "{row}");
        assert!((10000..=10002).contains(&fields[3]), "{row}");
    }
    Ok(())
}

#[test]
fn twin_uses_the_parent_of_an_explicit_foreign_key_as_a_key() -> TestResult {
    let dir = Workspace::new("fk")?;
    dir.put("parent.csv", "serial\n4000\n4001\n4002\n")?;
    dir.put("child.csv", "ref\n4000\n4001\n4002\n")?;
    success(dir.run(&[
        "twin",
        "parent.csv",
        "child.csv",
        "--fk",
        "child.ref=parent.serial",
        "--format",
        "csv",
        "--out",
        "out",
        "--seed",
        "42",
    ])?);
    let parent = fs::read_to_string(dir.0.join("out/parent.csv"))?;
    let child = fs::read_to_string(dir.0.join("out/child.csv"))?;
    assert_eq!(parent, "serial\n1\n2\n3\n");
    assert_eq!(
        child.lines().skip(1).collect::<HashSet<_>>(),
        HashSet::from(["1", "2", "3"])
    );
    Ok(())
}

#[test]
fn twin_reports_when_the_observed_range_cannot_supply_enough_distinct_integers() -> TestResult {
    let dir = Workspace::new("range_exhausted")?;
    dir.put("in.csv", "amount\n10000\n10001\n10002\n")?;
    let output = dir.run(&["twin", "in.csv", "--rows", "4", "--out", "out.csv"])?;
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("not enough distinct integers"), "{stderr}");
    assert!(!dir.0.join("out.csv").exists());
    Ok(())
}

#[test]
fn twin_keeps_unique_integer_measures_in_range_when_rows_share_parent_keys() -> TestResult {
    let dir = Workspace::new("fk_measure")?;
    dir.put(
        "parent.csv",
        "serial,meter_reading\n4000,90000\n4001,90025\n4002,90050\n4003,200000\n4004,250000\n4005,300000\n",
    )?;
    dir.put(
        "child.csv",
        "ref,meter_reading\n4000,90000\n4001,90025\n4002,90050\n",
    )?;
    success(dir.run(&[
        "twin",
        "parent.csv",
        "child.csv",
        "--fk",
        "child.ref=parent.serial",
        "--rows",
        "20",
        "--format",
        "csv",
        "--out",
        "out",
        "--seed",
        "42",
    ])?);
    let csv = fs::read_to_string(dir.0.join("out/child.csv"))?;
    let mut readings = HashSet::new();
    for row in csv.lines().skip(1) {
        let (_, amount) = row.split_once(',').ok_or("missing generated measure")?;
        let amount = amount.parse::<i64>()?;
        assert!((90000..=90050).contains(&amount), "{row}");
        assert!(readings.insert(amount), "duplicate measure {amount}");
    }
    assert_eq!(readings.len(), 20);
    Ok(())
}

#[test]
fn streaming_count_uses_the_source_header() -> TestResult {
    let dir = Workspace::new("streaming_count")?;
    dir.put(
        "orders.csv",
        "Order Region,Quantity\nNorth,1\nSouth,2\nNorth,3\n",
    )?;
    dir.put(
        "count.dana",
        r#"module CountOrders

schema Order
  region: Text from "Order Region"
  quantity: Int from "Quantity"
end

fn main(files: ReadFiles, console: Console): Int
  (orders, _bad) = try files.read_csv("orders.csv", as: Order)
  console.print_table(orders |> group_by(.region) |> summarize(n: count()))
  0
end
"#,
    )?;
    let vm = success(dir.run(&["run", "count.dana"])?);
    let oracle = success(dir.run(&["run", "--oracle", "count.dana"])?);
    assert_eq!(vm, oracle);
    for (region, count) in [("North", "2"), ("South", "1")] {
        assert!(
            vm.lines().any(|line| line
                .split_whitespace()
                .filter(|part| *part != "|")
                .eq([region, count])),
            "{vm}"
        );
    }
    Ok(())
}
