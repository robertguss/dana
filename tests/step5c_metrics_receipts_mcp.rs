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
    assert_eq!(receipt.payload.metric_value.as_deref(), Some("7.25"));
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
