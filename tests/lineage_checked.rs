#![forbid(unsafe_code)]

use std::fs;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use dana::formats::json::{JsonValue, parse_json};
use dana::lineage::{
    CodebaseIndex, LineageFormat, build_codebase_index, fetch_modb_locked_db, render_lineage,
};
use dana::net::https::HttpsClientConfig;
use dana::net::local_http::{local_http_request_bytes, parse_loopback_authority};

type TestResult = Result<(), Box<dyn std::error::Error>>;

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Result<Self, std::io::Error> {
        static ID: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "dana-checked-lineage-{}-{}",
            std::process::id(),
            ID.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path)?;
        Ok(Self(path))
    }

    fn write(&self, file: &str, content: &str) -> Result<PathBuf, std::io::Error> {
        let path = self.0.join(file);
        fs::write(&path, content)?;
        Ok(path)
    }

    fn checked(&self, src: &str) -> Result<CodebaseIndex, Box<dyn std::error::Error>> {
        let path = self.write("pipeline.dana", src)?;
        let index = build_codebase_index(std::slice::from_ref(&path))?;
        if !index.incomplete.is_empty() {
            let output = std::process::Command::new(env!("CARGO_BIN_EXE_dana"))
                .arg("check")
                .arg(path)
                .output()?;
            return Err(format!(
                "{:?}\n{}",
                index.incomplete,
                String::from_utf8_lossy(&output.stderr)
            )
            .into());
        }
        Ok(index)
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn ds<'a>(array: &'a JsonValue, name: &str) -> Option<&'a JsonValue> {
    let JsonValue::Array(items) = array else {
        return None;
    };
    items
        .iter()
        .find(|item| item.get("name").and_then(JsonValue::as_str) == Some(name))
}

#[test]
fn lineage_effective_tags_control_flow_scope_and_no_constant_value_origins() -> TestResult {
    let fixture = Fixture::new()?;
    let index = fixture.checked(
        r#"module Flows
schema Sensitive
  id: Int
  rank: Int [ferpa]
end
schema Public
  id: Int
  rank: Int
end

fn selected(rows: Table(Sensitive), cutoff: Int, console: Console(allows: [ferpa])) : Unit
  kept = rows
    |> where(.rank > cutoff)
    |> sort_by(.rank)
    |> dedupe_by(.id)
    |> limit(2)
    |> select(.id)
  console.print_table(kept)
end

fn counting(rows: Table(Public), console: Console) : Unit
  console.print_table(rows |> summarize(n: count(), fixed: sum(1)))
end
"#,
    )?;
    assert!(index.column_lineage.iter().any(|e| {
        e.from_dataset == "param:Flows.selected:rows"
            && e.from_col == "rank"
            && e.to_col == "id"
            && e.sink_tags == ["ferpa"]
            && e.transform == "SORT"
    }));
    assert!(index.column_lineage.iter().any(|e| {
        e.from_dataset == "param:Flows.selected:cutoff"
            && e.to_col == "id"
            && e.sink_tags == ["ferpa"]
            && e.transform == "FILTER"
    }));
    assert!(
        !index
            .column_lineage
            .iter()
            .any(|e| e.to_col == "n" || e.to_col == "fixed")
    );
    let event = parse_json(&render_lineage(&index, LineageFormat::OpenLineage))?;
    let outputs = event.get("outputs").ok_or("no outputs")?;
    let fields = ds(outputs, "console:stdout")
        .and_then(|x| x.get("facets"))
        .and_then(|x| x.get("columnLineage"))
        .and_then(|x| x.get("fields"))
        .ok_or("no output fields")?;
    assert_eq!(
        fields.get("fixed").and_then(|x| x.get("inputFields")),
        Some(&JsonValue::Array(vec![]))
    );
    assert_eq!(
        fields.get("n").and_then(|x| x.get("inputFields")),
        Some(&JsonValue::Array(vec![]))
    );
    Ok(())
}

#[test]
fn lineage_selective_suppression_and_masked_origin_survive_merges() -> TestResult {
    let fixture = Fixture::new()?;
    let idx = fixture.checked(
        r#"module Masked
schema Cohort
  group: Text [ferpa]
  score: Int [ferpa]
end
schema People
  id: Int
  name: Text [pii]
  label: Text
end

fn groups(rows: Table(Cohort), console: Console(allows: [ferpa])) : Unit
  grouped = rows |> group_by(.group)
    |> summarize(n: count(), max_score: max(.score))
    |> suppress_small_groups(min: 5)
  console.print_table(grouped)
end

fn cells(rows: Table(Cohort), console: Console(allows: [ferpa])) : Unit
  output = rows |> suppress_small_cells(by: [.group], min: 2)
  console.print_table(output)
end

fn blend(people: Table(People), alternate: Table(People), console: Console) : Unit
  a = people |> redact(.name) |> select(label: .name)
  b = alternate |> select(.label)
  console.print_table(a |> union(b))
end
"#,
    )?;
    let edges = &idx.column_lineage;
    assert!(
        edges
            .iter()
            .any(|e| e.from_dataset == "param:Masked.groups:rows"
                && e.from_col == "score"
                && e.to_col == "max_score"
                && e.sink_tags == ["ferpa"]
                && !e.masked)
    );
    assert!(
        edges
            .iter()
            .any(|e| e.from_dataset == "param:Masked.groups:rows"
                && e.from_col == "group"
                && e.to_col == "group"
                && e.sink_tags == ["ferpa"]
                && e.transform == "DIRECT"
                && !e.masked)
    );
    assert!(
        edges
            .iter()
            .any(|e| e.from_dataset == "param:Masked.cells:rows"
                && e.from_col == "score"
                && e.to_col == "score"
                && e.sink_tags == ["ferpa"]
                && !e.masked)
    );
    assert!(
        edges
            .iter()
            .any(|e| e.from_dataset == "param:Masked.cells:rows"
                && e.from_col == "group"
                && e.to_col == "group"
                && e.sink_tags.is_empty()
                && e.masked)
    );
    assert!(
        edges
            .iter()
            .any(|e| e.from_dataset == "param:Masked.blend:people"
                && e.from_col == "name"
                && e.to_col == "label"
                && e.masked)
    );
    assert!(
        edges
            .iter()
            .any(|e| e.from_dataset == "param:Masked.blend:alternate"
                && e.from_col == "label"
                && e.to_col == "label"
                && !e.masked)
    );
    let html = render_lineage(&idx, LineageFormat::Html);
    assert!(html.contains("sensitive sink"));
    assert!(html.contains("declassified"));
    Ok(())
}

#[test]
fn lineage_join_pivots_aliases_and_window_keep_actual_columns() -> TestResult {
    let fixture = Fixture::new()?;
    let idx = fixture.checked(
        r#"module Layout
schema Rows
  id: Int
  amount: Int
  quarter: Text
end
schema Other
  id: Int
  amount: Int
end

fn joined(l: Table(Rows), r: Table(Rows), console: Console) : Unit
  console.print_table(l |> join_many(r, on: .id, suffixes: ("_l", "_r")))
end

fn lookup(l: Table(Rows), r: Table(Other), console: Console) : Unit
  console.print_table(l |> semi_join(r, on: .id))
  console.print_table(l |> anti_join(r, on: .id))
end

fn pivots(l: Table(Rows), out: WriteFiles("out")) : Result(Int, Text)
  w = l |> pivot_wider(names_from: .quarter, values_from: .amount, columns: ["q1", "q2"], fill: 0)
  melted = w |> pivot_longer(cols: [.q1, .q2], names_to: "quarter_name", values_to: "value")
  try out.write_csv("melt.csv", melted)
  try out.write_csv("wide.csv", w)
  Ok(0)
end

fn rank(l: Table(Other), console: Console) : Unit
  ranked = l |> window(amount: row_number(), order: .id)
  console.print_table(ranked |> select(a: .amount, b: .amount))
end
"#,
    )?;
    let has = |ds: &str, from: &str, to: &str, transform: &str| {
        idx.column_lineage.iter().any(|e| {
            e.from_dataset == ds && e.from_col == from && e.to_col == to && e.transform == transform
        })
    };
    assert!(has("param:Layout.joined:l", "amount", "amount_l", "DIRECT"));
    assert!(has("param:Layout.joined:r", "amount", "amount_r", "DIRECT"));
    assert!(has("param:Layout.lookup:r", "id", "amount", "JOIN"));
    assert!(
        !idx.column_lineage
            .iter()
            .any(|e| e.from_dataset == "param:Layout.lookup:r" && e.from_col == "amount")
    );
    assert!(has("param:Layout.pivots:l", "amount", "q1", "AGGREGATION"));
    assert!(has("param:Layout.pivots:l", "amount", "q2", "AGGREGATION"));
    assert!(
        !idx.column_lineage
            .iter()
            .any(|e| e.to_col == "quarter_name" && e.from_col == "amount")
    );
    assert!(has("param:Layout.rank:l", "id", "a", "WINDOW"));
    assert!(has("param:Layout.rank:l", "id", "b", "WINDOW"));
    assert!(
        !idx.column_lineage
            .iter()
            .any(|e| e.from_dataset == "param:Layout.rank:l" && e.from_col == "amount")
    );
    Ok(())
}

#[test]
fn lineage_tuple_quarantine_known_writer_aliases_xlsx_and_unique_runs() -> TestResult {
    let fixture = Fixture::new()?;
    let idx = fixture.checked(r#"module Io
schema Row
  id: Int
  email: Text [pii]
end

fn cleaned(t: Table(Row)) : Table(Row)
  t
end

fn main(files: ReadFiles, out: WriteFiles("out/", allows: [pii])) : Result(Int, Text)
  path = "people" + ".csv"
  (good, bad) = try files.read_csv(path, as: Row)
  writer = out
  try writer.write_csv("quarantine.csv", bad)
  try writer.write_xlsx("sheets.xlsx", sheets: {"Clean": cleaned(good), "Safe": good |> drop(.email)})
  Ok(0)
end
"#)?;
    assert!(idx.column_lineage.iter().any(|e| {
        e.from_dataset == "file:people.csv"
            && e.from_col == "email"
            && e.to_dataset == "file:out/quarantine.csv"
            && e.to_col == "raw_value"
            && e.sink_tags == ["pii"]
    }));
    assert!(idx.column_lineage.iter().any(|e| {
        e.from_dataset == "file:people.csv"
            && e.from_col == "email"
            && e.to_dataset == "file:out/sheets.xlsx#sheet=Clean"
            && e.to_col == "email"
    }));
    assert!(
        idx.column_lineage
            .iter()
            .any(|e| e.to_dataset == "file:out/sheets.xlsx#sheet=Safe" && e.to_col == "id")
    );
    let event = parse_json(&render_lineage(&idx, LineageFormat::OpenLineage))?;
    let next = parse_json(&render_lineage(&idx, LineageFormat::OpenLineage))?;
    assert_ne!(event.get("run"), next.get("run"));
    let input_datasets = event.get("inputs").ok_or("missing input datasets")?;
    let dataset =
        ds(input_datasets, "file:people.csv").ok_or("physical CSV not an input dataset")?;
    let schema = dataset
        .get("facets")
        .and_then(|f| f.get("schema"))
        .ok_or("missing physical schema")?;
    let Some(JsonValue::Array(fields)) = schema.get("fields") else {
        return Err("missing input fields".into());
    };
    assert!(fields.iter().all(|f| f.get("type").is_none()));
    Ok(())
}

#[test]
fn lineage_bare_filename_imports_and_reports_invalid_files() -> TestResult {
    let fixture = Fixture::new()?;
    fixture.write(
        "helper.dana",
        r#"module Helper
expose get
fn get() : Result(Int, Text)
  Ok(1)
end
"#,
    )?;
    fixture.write(
        "pipeline.dana",
        r#"module Main
use Helper
fn main() : Result(Int, Text)
  Helper.get()
end
"#,
    )?;
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_dana"))
        .current_dir(&fixture.0)
        .args(["lineage", "--format", "json", "pipeline.dana"])
        .output()?;
    assert!(output.status.success(), "{:?}", output);
    let report = parse_json(std::str::from_utf8(&output.stdout)?)?;
    assert_eq!(
        report.get("lineage_complete"),
        Some(&JsonValue::Bool(true)),
        "{report:?}"
    );
    assert!(
        std::str::from_utf8(&output.stdout)?.contains("Helper.get"),
        "{report:?}"
    );
    let bad = fixture.write(
        "invalid.dana",
        "module Invalid\nfn main() : Int\n  missing\nend\n",
    )?;
    let bad = build_codebase_index(std::slice::from_ref(&bad))?;
    assert!(
        bad.incomplete
            .iter()
            .any(|reason| reason.ends_with("type checking failed"))
    );
    let event = parse_json(&render_lineage(&bad, LineageFormat::OpenLineage))?;
    let docs = event
        .get("job")
        .and_then(|job| job.get("facets"))
        .and_then(|facets| facets.get("documentation"))
        .and_then(|doc| doc.get("description"))
        .and_then(JsonValue::as_str)
        .ok_or("partial lineage note missing from OpenLineage event")?;
    assert!(docs.contains("Partial") && !docs.contains("invalid.dana"));
    Ok(())
}

#[test]
fn lineage_db_read_and_write_aliases_retain_self_edges() -> TestResult {
    let fixture = Fixture::new()?;
    fixture.write(
        "schema.lock",
        r#"version 1
db Warehouse dialect sqlite
  table "people"
    col id: Int pk
    col name: Text
  end
end
"#,
    )?;
    let index = fixture.checked(
        r#"module DbFlow

schema Person
  id: Int
  name: Text
end

fn main(read: ReadDB(Warehouse), write: WriteTable(Warehouse, "people")) : Result(Int, Text)
  input = read
  output = write
  rows = input.table(Person, from: "people")
  _stats = try output.upsert(rows, key: .id)
  Ok(0)
end
"#,
    )?;
    assert!(
        index.column_lineage.iter().any(|e| {
            e.from_dataset == "db:Warehouse::people"
                && e.to_dataset == e.from_dataset
                && e.from_col == "name"
                && e.to_col == e.from_col
        }),
        "{:?}",
        index.column_lineage
    );
    Ok(())
}

#[test]
fn lineage_loop_carries_origins_and_unresolved_reads_do_not_merge() -> TestResult {
    let fixture = Fixture::new()?;
    let index = fixture.checked(
        r#"module Loops
schema Row
  id: Int
end

fn gather(a: Table(Row), b: Table(Row), console: Console) : Unit
  var state = a
  for i in [1, 2]
    state = b
  end
  console.print_table(state)
end
"#,
    )?;
    for name in ["a", "b"] {
        assert!(
            index.column_lineage.iter().any(|e| {
                e.from_dataset == format!("param:Loops.gather:{name}") && e.to_col == "id"
            }),
            "{:?}",
            index.column_lineage
        );
    }

    let script = fixture.write(
        "unresolved.dana",
        r#"module Unknown
schema Row
  id: Int
end

fn both(files: ReadFiles, a: Text, b: Text, out: WriteFiles("out/")) : Result(Int, Text)
  (r1, _bad1) = try files.read_csv(a, as: Row)
  (r2, _bad2) = try files.read_csv(b, as: Row)
  try out.write_csv("a.csv", r1)
  try out.write_csv("b.csv", r2)
  Ok(0)
end
"#,
    )?;
    let index = build_codebase_index(&[script])?;
    assert!(!index.incomplete.is_empty());
    let reads = index
        .column_lineage
        .iter()
        .filter_map(|e| {
            e.from_dataset
                .starts_with("unresolved:file-read:")
                .then_some(e.from_dataset.as_str())
        })
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(reads.len(), 2, "{:?}", index.column_lineage);
    Ok(())
}

#[test]
fn lineage_deep_checked_pipeline_uses_an_iterative_plan_walk() -> TestResult {
    let fixture = Fixture::new()?;
    let mut src = String::from(
        "module Deep\nschema Row\n  id: Int\nend\n\
         fn inspect(rows: Table(Row), console: Console) : Unit\n  output = rows\n",
    );
    for _ in 0..1500 {
        src.push_str("    |> select(.id)\n");
    }
    src.push_str("  console.print_table(output)\nend\n");
    let index = fixture.checked(&src)?;
    assert!(
        index
            .column_lineage
            .iter()
            .any(|e| { e.from_dataset == "param:Deep.inspect:rows" && e.to_col == "id" })
    );
    Ok(())
}

fn localhost_reply(response: Vec<u8>) -> Result<(String, thread::JoinHandle<()>), std::io::Error> {
    let listener = TcpListener::bind("127.0.0.1:0")?;
    let port = listener.local_addr()?.port();
    let handle = thread::spawn(move || {
        if let Ok((mut stream, _)) = listener.accept() {
            let mut request = [0; 1024];
            let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
            let _ = stream.read(&mut request);
            let _ = stream.write_all(&response);
        }
    });
    Ok((format!("http://localhost:{port}"), handle))
}

#[test]
fn modb_shared_client_checks_status_framing_and_body_size() -> TestResult {
    let (url, handle) = localhost_reply(
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nD\r\n{\"tables\":[]}\r\n0\r\n\r\n"
            .to_vec(),
    )?;
    assert!(fetch_modb_locked_db("Test", &url)?.tables.is_empty());
    handle.join().map_err(|_| "loopback fixture failed")?;

    for message in [
        "HTTP/1.1 404 Not Found\r\nContent-Length: 13\r\n\r\n{\"tables\":[]}",
        "HTTP/1.1 200 OK\r\nContent-Length: 5000000\r\n\r\n{\"tables\":[]}",
        "HTTP/1.1 200 OK\r\nContent-Length: 20\r\n\r\n{\"tables\":[]}",
        "HTTP/1.1 200 OK\r\nContent-Length: 13\r\nTransfer-Encoding: chunked\r\n\r\nD\r\n{\"tables\":[]}\r\n0\r\n\r\n",
    ] {
        let (url, handle) = localhost_reply(message.as_bytes().to_vec())?;
        assert!(fetch_modb_locked_db("Test", &url).is_err(), "{message}");
        handle.join().map_err(|_| "loopback fixture failed")?;
    }
    Ok(())
}

#[test]
fn localhost_http_has_one_wall_clock_deadline() -> TestResult {
    let listener = TcpListener::bind("127.0.0.1:0")?;
    let authority = parse_loopback_authority(&listener.local_addr()?.to_string())?;
    let worker = thread::spawn(move || {
        if let Ok((mut stream, _)) = listener.accept() {
            let mut req = [0; 1024];
            let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
            let _ = stream.read(&mut req);
            for byte in b"HTTP/1.1 200 OK\r\n" {
                if stream.write_all(&[*byte]).is_err() {
                    break;
                }
                thread::sleep(Duration::from_millis(150));
            }
        }
    });
    let start = Instant::now();
    let result = local_http_request_bytes(
        "GET",
        "/",
        &authority,
        &[],
        None,
        &HttpsClientConfig {
            timeout_secs: 1,
            ..HttpsClientConfig::default()
        },
    );
    assert!(result.is_err());
    assert!(
        start.elapsed() < Duration::from_millis(2250),
        "one deadline did not stop a trickling response"
    );
    worker.join().map_err(|_| "loopback fixture failed")?;
    Ok(())
}
