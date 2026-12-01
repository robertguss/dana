use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::PathBuf;
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::thread;

use dana::base::FileId;
use dana::check::parse_policy;
use dana::formats::quarantine::{QuarantineRecord, read_quarantine_jsonl, write_quarantine_jsonl};
use dana::net::s3::{
    S3Config, s3_get_object, s3_get_object_range, s3_head_object, s3_list_objects, s3_put_object,
    s3_read_parquet_tail_range, sign_sigv4_request,
};

type TestResult = Result<(), String>;

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dana_w31_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    assert!(fs::create_dir_all(&dir).is_ok());
    dir
}

fn dana_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_dana"))
}

#[test]
fn sigv4_signature_is_deterministic_and_s3_client_supports_put_list_head_get_and_range()
-> TestResult {
    let sig1 = sign_sigv4_request(
        "GET",
        "/my-bucket/data.parquet",
        &[("list-type", "2"), ("prefix", "reports/")],
        "s3.us-east-1.amazonaws.com",
        "us-east-1",
        "AKIAIOSFODNN7EXAMPLE",
        "wJalrXUtnFEMI/K7MDENG/bPxRfiCYEXAMPLEKEY",
        "20260401T120000Z",
        b"",
    );
    assert!(sig1.authorization.starts_with(
        "AWS4-HMAC-SHA256 Credential=AKIAIOSFODNN7EXAMPLE/20260401/us-east-1/s3/aws4_request"
    ));
    assert_eq!(sig1.payload_sha256.len(), 64);

    // Parse `allow s3` policy directive
    let pol = parse_policy(
        FileId(0),
        "version 1\nallow s3 \"analytics/exports/\" tags [pii]\n",
    )
    .map_err(|d| d.message().to_string())?;
    assert_eq!(pol.allow_s3.len(), 1);
    assert_eq!(pol.allow_s3[0].0, "analytics/exports/");

    // Local mock S3/R2 server verifying SigV4 headers + PUT/LIST/HEAD/GET/Range
    let listener = TcpListener::bind("127.0.0.1:0").map_err(|e| e.to_string())?;
    let port = listener.local_addr().map_err(|e| e.to_string())?.port();
    let store: Arc<Mutex<HashMap<String, Vec<u8>>>> = Arc::new(Mutex::new(HashMap::new()));
    let store_srv = Arc::clone(&store);
    let srv = thread::spawn(move || {
        for _ in 0..7 {
            let Ok((mut s, _)) = listener.accept() else {
                break;
            };
            let mut buf = vec![0u8; 65536];
            let Ok(n) = s.read(&mut buf) else {
                continue;
            };
            let raw = &buf[..n];
            let Some(hdr_end) = raw.windows(4).position(|w| w == b"\r\n\r\n") else {
                continue;
            };
            let hdr_text = String::from_utf8_lossy(&raw[..hdr_end]);
            let body = &raw[hdr_end + 4..];
            assert!(
                hdr_text.contains("Authorization: AWS4-HMAC-SHA256"),
                "missing SigV4 header: {hdr_text}"
            );
            let req_line = hdr_text.lines().next().unwrap_or("");
            let mut parts = req_line.split_whitespace();
            let method = parts.next().unwrap_or("");
            let target = parts.next().unwrap_or("/");
            let (path, query) = target.split_once('?').unwrap_or((target, ""));
            let mut range_hdr = None;
            for line in hdr_text.lines().skip(1) {
                if let Some((k, v)) = line.split_once(':')
                    && k.eq_ignore_ascii_case("range")
                {
                    range_hdr = Some(v.trim().to_string());
                }
            }

            let mut guard = store_srv.lock().unwrap();
            let resp = match method {
                "PUT" => {
                    guard.insert(path.to_string(), body.to_vec());
                    b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\nConnection: close\r\n\r\n".to_vec()
                }
                "HEAD" => {
                    if let Some(data) = guard.get(path) {
                        format!(
                            "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                            data.len()
                        )
                        .into_bytes()
                    } else {
                        b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                            .to_vec()
                    }
                }
                "GET" if query.contains("list-type=2") => {
                    let mut xml = String::from("<ListBucketResult>");
                    for k in guard.keys() {
                        let stripped = k.trim_start_matches("/bucket/");
                        xml.push_str(&format!("<Contents><Key>{stripped}</Key></Contents>"));
                    }
                    xml.push_str("</ListBucketResult>");
                    format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/xml\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{xml}",
                        xml.len()
                    )
                    .into_bytes()
                }
                "GET" => {
                    if let Some(data) = guard.get(path) {
                        let slice = if let Some(rh) = range_hdr {
                            let nums = rh.strip_prefix("bytes=").unwrap_or("0-0");
                            let (a, b) = nums.split_once('-').unwrap_or(("0", "0"));
                            let s_idx = a.parse::<usize>().unwrap_or(0);
                            let e_idx = b
                                .parse::<usize>()
                                .unwrap_or_else(|_| data.len().saturating_sub(1));
                            &data[s_idx..=e_idx.min(data.len() - 1)]
                        } else {
                            data.as_slice()
                        };
                        let mut out = format!(
                            "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                            slice.len()
                        )
                        .into_bytes();
                        out.extend_from_slice(slice);
                        out
                    } else {
                        b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                            .to_vec()
                    }
                }
                _ => b"HTTP/1.1 405 Method Not Allowed\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                    .to_vec(),
            };
            let _ = s.write_all(&resp);
            let _ = s.flush();
            let _ = s.shutdown(std::net::Shutdown::Write);
        }
    });

    let cfg = S3Config {
        endpoint_url: format!("http://127.0.0.1:{port}"),
        region: "auto".to_string(),
        bucket: "bucket".to_string(),
        prefix: "analytics".to_string(),
        access_key_id: "TESTKEY".to_string(),
        secret_access_key: "TESTSECRET".to_string(),
        session_token: None,
    };

    let payload = b"PAR1hello_world_parquet_payload_PAR1";
    s3_put_object(&cfg, "part0.parquet", payload, "application/octet-stream")?;
    let keys = s3_list_objects(&cfg, "")?;
    assert!(keys.iter().any(|k| k.ends_with("part0.parquet")));
    let size = s3_head_object(&cfg, "part0.parquet")?;
    assert_eq!(size, payload.len() as u64);
    let got = s3_get_object(&cfg, "part0.parquet")?;
    assert_eq!(got, payload);
    let range = s3_get_object_range(&cfg, "part0.parquet", 0, 3)?;
    assert_eq!(range, b"PAR1");
    let tail = s3_read_parquet_tail_range(&cfg, "part0.parquet", 16)?;
    assert!(tail.ends_with(b"PAR1"));
    let _ = srv.join();
    Ok(())
}

#[test]
fn quarantine_redacts_pii_and_dana_replay_heals_rows() -> TestResult {
    let dir = temp_dir("replay");
    let q_path = dir.join("bad_rows.quarantine.jsonl");
    let mut f1 = BTreeMap::new();
    f1.insert("id".to_string(), "1".to_string());
    f1.insert("email".to_string(), "secret_alice@example.com".to_string());
    f1.insert("amount".to_string(), "BAD_NUM".to_string());
    write_quarantine_jsonl(
        &q_path,
        &[QuarantineRecord {
            row_number: 4,
            reason: "invalid Int `BAD_NUM`".to_string(),
            fields: f1,
            redacted_cols: Vec::new(),
        }],
        &["email".to_string()],
    )?;

    let raw_q = fs::read_to_string(&q_path).map_err(|e| e.to_string())?;
    assert!(!raw_q.contains("secret_alice@example.com"));
    assert!(raw_q.contains("[REDACTED]"));
    let loaded = read_quarantine_jsonl(&q_path)?;
    assert_eq!(loaded.len(), 1);
    assert_eq!(loaded[0].row_number, 4);

    let schema_file = dir.join("schema.dana");
    fs::write(
        &schema_file,
        "module ReplaySchema\nschema Sale\n  id: Int\n  email: Text [pii]\n  amount: Int\nend\n",
    )
    .map_err(|e| e.to_string())?;
    let out_csv = dir.join("healed.csv");
    let replay = Command::new(dana_bin())
        .args([
            "replay",
            &q_path.display().to_string(),
            "--schema-file",
            &schema_file.display().to_string(),
            "--schema",
            "Sale",
            "--fix-row",
            "4:amount=250",
            "--out",
            &out_csv.display().to_string(),
            "--json",
        ])
        .output()
        .map_err(|e| e.to_string())?;
    assert!(
        replay.status.success(),
        "dana replay failed: {}",
        String::from_utf8_lossy(&replay.stderr)
    );
    assert!(String::from_utf8_lossy(&replay.stdout).contains("\"healed_rows\":1"));
    let healed_csv = fs::read_to_string(&out_csv).map_err(|e| e.to_string())?;
    assert!(healed_csv.contains("1,[REDACTED],250"));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
