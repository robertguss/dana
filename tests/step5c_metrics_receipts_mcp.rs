#![forbid(unsafe_code)]

use std::fs;
use std::io::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use dana::attest::parse_receipt_json;
use dana::formats::json::{JsonValue, parse_json};

fn fixture() -> &'static str {
    r#"
module Revenue

schema Order
  metric: Text
  amount: Decimal
end

metric net_revenue(orders: Table(Order)) : Decimal
  orders |> where(.metric == "sale") |> summarize(rev: sum(.amount)) |> .first!.rev
end

fn report_total(orders: Table(Order)) : Decimal
  net_revenue(orders)
end
"#
}

struct Workspace(PathBuf);

impl Workspace {
    fn new(tag: &str) -> Self {
        let path = std::env::temp_dir().join(format!("dana-metrics-{tag}-{}", std::process::id()));
        fs::create_dir_all(&path).expect("metric test workspace");
        fs::write(path.join("revenue.dana"), fixture()).expect("metric script");
        fs::write(
            path.join("orders.csv"),
            "metric,amount\nsale,4.25\nsale,3\nrefund,-2\n",
        )
        .expect("metric inputs");
        Self(path)
    }

    fn dana(&self) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_dana"));
        cmd.current_dir(&self.0);
        cmd
    }
}

impl Drop for Workspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn metric_receipts_verify_with_a_pinned_key() {
    let workspace = Workspace::new("cli");
    let output = workspace
        .dana()
        .args([
            "metric",
            "eval",
            "revenue.dana",
            "net_revenue",
            "--inputs",
            r#"{"orders":"orders.csv"}"#,
            "--ephemeral-dev-key",
            "--out-receipt",
            "net.dana-receipt.json",
        ])
        .output()
        .expect("metric eval");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let parsed = parse_json(&String::from_utf8_lossy(&output.stdout)).expect("metric result JSON");
    assert_eq!(
        parsed.get("value").and_then(JsonValue::as_str),
        Some("7.25")
    );
    assert_eq!(
        parsed.get("input_rows").and_then(JsonValue::as_i64),
        Some(3)
    );
    assert_eq!(
        parsed.get("formal_tier").and_then(JsonValue::as_str),
        Some("core-v1.0-lean-verified")
    );
    let receipt_file = workspace.0.join("net.dana-receipt.json");
    let raw_receipt = fs::read_to_string(&receipt_file).expect("metric receipt");
    let receipt = parse_receipt_json(&raw_receipt).expect("parse metric receipt");
    assert_eq!(receipt.payload.metric_name.as_deref(), Some("net_revenue"));
    assert_eq!(receipt.payload.metric_value.as_deref(), Some(r#""7.25""#));
    assert_eq!(receipt.payload.input_rows, Some(3));
    assert_eq!(receipt.payload.inputs.len(), 1);
    for key in [&receipt.public_key_hex, &"00".repeat(32)] {
        let verified = workspace
            .dana()
            .args(["verify", "net.dana-receipt.json", "--pubkey", key])
            .output()
            .expect("verify command");
        assert_eq!(verified.status.success(), *key == receipt.public_key_hex);
    }
    fs::write(
        workspace.0.join("dana.policy"),
        format!("version 1\ntrust pubkey \"{}\"\n", receipt.public_key_hex),
    )
    .expect("write pinned policy");
    assert!(
        workspace
            .dana()
            .args(["verify", "net.dana-receipt.json"])
            .output()
            .expect("policy verification")
            .status
            .success()
    );
    let mut report = dana::oracle::value::ReportVal::default();
    report.push_kpi_row(vec![("net_revenue".into(), "7.25".into(), None)]);
    let html = dana::viz::report::render_html_report_with_metric_receipts(
        &report,
        std::slice::from_ref(&receipt),
    );
    assert!(html.contains("<summary>Metric receipt</summary>"));
    assert!(
        html.contains(
            receipt
                .payload
                .metric_sha256
                .as_deref()
                .expect("metric hash")
        )
    );
    fs::write(&receipt_file, raw_receipt.replace("7.25", "9.25")).expect("alter receipt");
    let invalid = workspace
        .dana()
        .args([
            "verify",
            "net.dana-receipt.json",
            "--pubkey",
            &receipt.public_key_hex,
        ])
        .output()
        .expect("verify altered receipt");
    assert!(!invalid.status.success());
}

#[test]
fn mcp_lists_and_attests_metrics() {
    let workspace = Workspace::new("mcp");
    let mut process = workspace
        .dana()
        .args(["mcp", "--ephemeral-dev-key"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("MCP process");
    let requests = concat!(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{\"name\":\"list_metrics\",\"arguments\":{\"script\":\"revenue.dana\"}}}\n",
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"tools/call\",\"params\":{\"name\":\"evaluate_metric\",\"arguments\":{\"script\":\"revenue.dana\",\"metric\":\"net_revenue\",\"inputs\":{\"orders\":\"orders.csv\"}}}}\n"
    );
    process
        .stdin
        .take()
        .expect("MCP stdin")
        .write_all(requests.as_bytes())
        .expect("MCP requests");
    let out = process.wait_with_output().expect("MCP responses");
    assert!(out.status.success());
    let text = String::from_utf8_lossy(&out.stdout);
    let payloads: Vec<_> = text
        .lines()
        .map(|line| {
            let frame = parse_json(line).expect("JSON-RPC response");
            let Some(JsonValue::Array(contents)) =
                frame.get("result").and_then(|val| val.get("content"))
            else {
                return JsonValue::Null;
            };
            let raw = contents
                .first()
                .and_then(|val| val.get("text"))
                .and_then(JsonValue::as_str)
                .expect("tool response");
            parse_json(raw).expect("structured tool response")
        })
        .collect();
    assert_eq!(payloads.len(), 2, "{text}");
    let metrics = match payloads[0].get("metrics") {
        Some(JsonValue::Array(metrics)) => metrics.as_slice(),
        _ => &[],
    };
    assert_eq!(metrics.len(), 1);
    assert_eq!(
        metrics[0].get("metric_sha256"),
        payloads[1].get("metric_sha256")
    );
    assert_eq!(
        payloads[1].get("value").and_then(JsonValue::as_str),
        Some("7.25")
    );
    assert!(matches!(
        payloads[1].get("receipt"),
        Some(JsonValue::Object(_))
    ));
}

#[test]
fn metric_requires_public_scalar_output_and_read_only_parameters() {
    let workspace = Workspace::new("types");
    for (declaration, message) in [
        (
            "metric m()\n  1\nend",
            "expected explicit metric return type",
        ),
        (
            "metric m(x: Int [pii]) : Int [pii]\n  x\nend",
            "explicit public scalar return type",
        ),
        (
            "metric m(out: Console) : Int\n  1\nend",
            "read-only capabilities",
        ),
    ] {
        fs::write(
            workspace.0.join("invalid.dana"),
            format!("module Invalid\n{declaration}\n"),
        )
        .expect("invalid metric");
        let outcome = workspace
            .dana()
            .args(["check", "invalid.dana"])
            .output()
            .expect("type check");
        assert!(!outcome.status.success());
        assert!(
            String::from_utf8_lossy(&outcome.stderr).contains(message),
            "{}",
            String::from_utf8_lossy(&outcome.stderr)
        );
    }
}

#[test]
fn metric_version_changes_with_the_canonical_declaration() {
    let workspace = Workspace::new("version");
    let digest = |source: &str| {
        fs::write(workspace.0.join("revenue.dana"), source).expect("metric source");
        let output = workspace
            .dana()
            .args([
                "metric",
                "eval",
                "revenue.dana",
                "net_revenue",
                "--inputs",
                r#"{"orders":"orders.csv"}"#,
            ])
            .output()
            .expect("evaluate version");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        parse_json(&String::from_utf8_lossy(&output.stdout))
            .expect("JSON response")
            .get("metric_sha256")
            .and_then(JsonValue::as_str)
            .expect("canonical hash")
            .to_owned()
    };
    let original = digest(fixture());
    assert_eq!(
        original,
        digest(&fixture().replace(") : Decimal", ")  :  Decimal"))
    );
    assert_ne!(
        original,
        digest(&fixture().replace("== \"sale\"", "== \"refund\""))
    );
}

#[test]
fn mcp_signing_key_lives_outside_the_workspace() {
    let workspace = Workspace::new("key-workspace");
    let private = Workspace::new("key-private");
    for (dir, should_start) in [(&workspace, false), (&private, true)] {
        let seed = dir.0.join("signing.seed");
        fs::write(&seed, "a1".repeat(32)).expect("signing key");
        let result = workspace
            .dana()
            .args(["mcp", "--attest-key"])
            .arg(seed)
            .stdin(Stdio::null())
            .output()
            .expect("MCP startup");
        assert_eq!(
            result.status.success(),
            should_start,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
}

#[test]
fn artifact_verification_rejects_metric_payloads() {
    let workspace = Workspace::new("domain");
    fs::write(
        workspace.0.join("value.dana"),
        "module Value\nmetric text() : Text\n  \"some value\"\nend\n",
    )
    .expect("metric source");
    let evaluated = workspace
        .dana()
        .args([
            "metric",
            "eval",
            "value.dana",
            "text",
            "--ephemeral-dev-key",
            "--out-receipt",
            "result.dana-receipt.json",
        ])
        .output()
        .expect("sign metric");
    assert!(
        evaluated.status.success(),
        "{}",
        String::from_utf8_lossy(&evaluated.stderr)
    );
    let raw = fs::read_to_string(workspace.0.join("result.dana-receipt.json")).expect("receipt");
    let receipt = parse_receipt_json(&raw).expect("signed metric");
    let key = receipt.public_key_hex.as_str();
    let artifact = workspace.0.join("artifact.txt");
    fs::write(
        artifact,
        receipt.payload.metric_value.as_ref().expect("metric value"),
    )
    .expect("artifact");
    fs::write(workspace.0.join("artifact.txt.dana-receipt.json"), raw).expect("sidecar");
    let invalid = workspace
        .dana()
        .args(["verify", "artifact.txt", "--pubkey", key])
        .output()
        .expect("file verification");
    assert!(
        String::from_utf8_lossy(&invalid.stderr)
            .contains("metric receipts cannot verify file artifacts")
    );
    assert!(
        workspace
            .dana()
            .args(["verify", "result.dana-receipt.json", "--pubkey", key])
            .output()
            .expect("metric verification")
            .status
            .success()
    );
}

#[test]
fn metric_table_bindings_share_alias_and_constraint_rules() {
    let workspace = Workspace::new("constraints");
    let source = r#"
module Revenue
schema Order
  amount: Int from "Order Amount" where . > 0
end
metric total(orders: Table(Order)) : Int
  orders.sum(.amount)
end
"#;
    fs::write(workspace.0.join("revenue.dana"), source).expect("metric source");
    fs::write(workspace.0.join("valid.csv"), "Order Amount\n5\n").expect("valid input");
    fs::write(workspace.0.join("invalid.csv"), "Order Amount\n0\n").expect("invalid input");
    for (data, valid) in [
        (r#"{"orders":"valid.csv"}"#, true),
        (r#"{"orders":"invalid.csv"}"#, false),
        (r#"{"orders":[{"Order Amount":5}]}"#, true),
        (r#"{"orders":[{"Order Amount":0}]}"#, false),
    ] {
        let output = workspace
            .dana()
            .args(["metric", "eval", "revenue.dana", "total", "--inputs", data])
            .output()
            .expect("metric evaluation");
        assert_eq!(
            output.status.success(),
            valid,
            "{data}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn metric_hash_includes_helper_and_constant_dependencies() {
    let workspace = Workspace::new("dependencies");
    let source = "module Revenue\nconst rate: Int = 2\nfn compute(x: Int) : Int\n  x * rate\nend\nmetric total(x: Int) : Int\n  compute(x)\nend\n";
    let run = |source: &str| {
        fs::write(workspace.0.join("revenue.dana"), source).expect("metric source");
        let output = workspace
            .dana()
            .args([
                "metric",
                "eval",
                "revenue.dana",
                "total",
                "--inputs",
                r#"{"x":4}"#,
                "--ephemeral-dev-key",
            ])
            .output()
            .expect("metric evaluation");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        parse_json(&String::from_utf8_lossy(&output.stdout)).expect("metric response")
    };
    fs::write(workspace.0.join("dana.policy"), "version 1\n").expect("policy");
    let first = run(source);
    for changed in [
        source.replace("x * rate", "x + rate"),
        source.replace("= 2", "= 3"),
    ] {
        assert_ne!(
            first.get("metric_sha256"),
            run(&changed).get("metric_sha256")
        );
    }
    let envelope = first.get("receipt").expect("receipt envelope");
    let receipt =
        parse_receipt_json(&dana::formats::json::to_json_compact(envelope)).expect("receipt");
    assert_eq!(
        receipt.payload.policy_sha256,
        dana::attest::sha256_file_hex(&workspace.0.join("dana.policy"))
    );
}

#[test]
fn metric_provenance_distinguishes_json_strings_and_null() {
    let workspace = Workspace::new("values");
    fs::write(workspace.0.join("revenue.dana"), "module Value\nmetric text() : Text\n  \"null\"\nend\nmetric optional() : Text?\n  none\nend\n")
        .expect("metric sources");
    for (metric, expected) in [("text", r#""null""#), ("optional", "null")] {
        let output = workspace
            .dana()
            .args([
                "metric",
                "eval",
                "revenue.dana",
                metric,
                "--ephemeral-dev-key",
                "--out-receipt",
                "values.dana-receipt.json",
            ])
            .output()
            .expect("evaluate metric");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let raw =
            fs::read_to_string(workspace.0.join("values.dana-receipt.json")).expect("receipt");
        assert_eq!(
            parse_receipt_json(&raw)
                .expect("signed receipt")
                .payload
                .metric_value
                .as_deref(),
            Some(expected)
        );
    }
}

#[test]
fn metric_rejects_paths_before_probing_the_filesystem() {
    let workspace = Workspace::new("paths");
    let outside = Workspace::new("outside");
    let existing = outside.0.join("orders.csv");
    let missing = outside.0.join("missing.csv");
    let failure = |path: &str| {
        let data = format!(
            r#"{{"orders":{}}}"#,
            dana::formats::json::to_json_compact(&JsonValue::Str(path.into()))
        );
        let output = workspace
            .dana()
            .args([
                "metric",
                "eval",
                "revenue.dana",
                "net_revenue",
                "--inputs",
                &data,
            ])
            .output()
            .expect("metric evaluation");
        assert!(!output.status.success());
        output.stderr
    };
    let rejection = failure(existing.to_str().expect("existing path"));
    assert!(String::from_utf8_lossy(&rejection).contains("must remain inside the workspace"));
    assert_eq!(rejection, failure(missing.to_str().expect("missing path")));
    assert_eq!(rejection, failure("../missing.csv"));
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&outside.0, workspace.0.join("linked"))
            .expect("outside symlink");
        assert_eq!(failure("linked/orders.csv"), failure("linked/missing.csv"));
    }
}

#[test]
fn metrics_reject_tagged_s3_grants() {
    let workspace = Workspace::new("s3");
    fs::write(workspace.0.join("revenue.dana"),
        "module Revenue\nmetric total(s3: S3Allow(\"example-bucket/public/\", allows: [pii])) : Int\n  1\nend\n")
        .expect("metric source");
    let output = workspace
        .dana()
        .args(["check", "revenue.dana"])
        .output()
        .expect("metric check");
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("metric S3Allow capabilities require an empty allows list")
    );
}

#[test]
fn live_clock_marks_metric_input_provenance_incomplete() {
    let workspace = Workspace::new("clock");
    fs::write(
        workspace.0.join("revenue.dana"),
        "module Metrics\nmetric moment(clock: Clock) : Timestamp\n  clock.now()\nend\n",
    )
    .expect("timestamp metric");
    let output = workspace
        .dana()
        .args([
            "metric",
            "eval",
            "revenue.dana",
            "moment",
            "--ephemeral-dev-key",
            "--out-receipt",
            "clock.dana-receipt.json",
        ])
        .output()
        .expect("evaluate clock");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let raw =
        fs::read_to_string(workspace.0.join("clock.dana-receipt.json")).expect("clock receipt");
    let receipt = parse_receipt_json(&raw).expect("signed clock receipt");
    assert_eq!(receipt.payload.provenance_complete, Some(false));
    assert_eq!(receipt.payload.input_rows, None);
}

#[test]
fn attested_run_embeds_metric_receipts_in_kpi_cards() {
    let workspace = Workspace::new("report");
    let source = r##"
module Metrics
use Report

metric total() : Int
  7
end

fn main(out: WriteFiles("out/")) : Int
  val = total()
  rep = Report.new("Metrics") |> add_kpi_row([("total", "#{val}")])
  try out.write_html("dashboard.html", rep)
  0
end
"##;
    fs::write(workspace.0.join("revenue.dana"), source).expect("report program");
    fs::create_dir(workspace.0.join("out")).expect("report directory");
    let path = workspace.0.join("out/dashboard.html");
    for attest in [false, true] {
        let mut command = workspace.dana();
        command.args(["run", "revenue.dana"]);
        if attest {
            command.args(["--attest", "--ephemeral-dev-key"]);
        }
        let output = command.output().expect("run report");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let html = fs::read_to_string(&path).expect("rendered report");
        assert_eq!(html.contains("<summary>Metric receipt</summary>"), attest);
    }
}

#[test]
fn imported_sources_and_active_locks_are_signed() {
    let workspace = Workspace::new("module-locks");
    fs::create_dir(workspace.0.join("vendor")).expect("vendor directory");
    let vendor_lock = workspace.0.join("vendor/vendor.lock");
    let schema_lock = workspace.0.join("schema.lock");
    fs::write(&vendor_lock, "version 1\n").expect("vendor lock");
    fs::write(
        &schema_lock,
        dana::db::schema_lock::format_schema_lock(&dana::db::schema_lock::SchemaLock::default()),
    )
    .expect("schema lock");
    fs::write(
        workspace.0.join("revenue.dana"),
        "module Revenue\nuse Pricing\nmetric total() : Int\n  Pricing.amount()\nend\n",
    )
    .expect("metric source");
    let evaluate = |amount| {
        fs::write(
            workspace.0.join("pricing.dana"),
            format!("module Pricing\nexpose amount\nfn amount() : Int\n  {amount}\nend\n"),
        )
        .expect("imported source");
        let output = workspace
            .dana()
            .args([
                "metric",
                "eval",
                "revenue.dana",
                "total",
                "--ephemeral-dev-key",
                "--out-receipt",
                "module.dana-receipt.json",
            ])
            .output()
            .expect("metric evaluation");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        parse_receipt_json(
            &fs::read_to_string(workspace.0.join("module.dana-receipt.json")).expect("receipt"),
        )
        .expect("signed payload")
        .payload
    };
    let first = evaluate(4);
    let next = evaluate(8);
    assert_ne!(first.metric_sha256, next.metric_sha256);
    assert_ne!(first.source_sha256, next.source_sha256);
    assert_eq!(
        first.vendor_lock_sha256,
        dana::attest::sha256_file_hex(&vendor_lock)
    );
    assert_eq!(
        first.schema_lock_sha256,
        dana::attest::sha256_file_hex(&schema_lock)
    );
}
