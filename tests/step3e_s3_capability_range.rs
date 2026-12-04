#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::io::{self, BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use dana::base::SourceMap;
use dana::check::{check_module, parse_policy};
use dana::core::syntax::{AggKind, ColSpec, ScalarTy, TableTy, TagSet};
use dana::formats::crypto::{hmac_sha256, sha256, to_hex_lower};
use dana::formats::parquet::{
    ParquetCompression, ParquetPruning, ParquetWriteOptions, read_parquet_from_s3,
    write_parquet_table_to_writer,
};
use dana::lower::lower_program;
use dana::net::s3::{Addressing, Client, Credentials, Scope};
use dana::oracle::{TableRow, TableVal, Val};
use dana::runtime::{RunConfig, run_program_tests};
use dana::syntax::parse_module;
use dana::vm::{VmConfig, run_program_tests_vm};

const POLICY: &str = "version 1\nallow s3 \"reports/team/\" tags []\n";
const ACCESS: &str = "EXAMPLE123";
const SECRET: &str = "a test-only signing key";
const TOKEN: &str = "Example+/session==";
const ETAG: &str = "\"stable-object\"";
const LIST_SOURCE: &str = r#"
module S3List

fn main(s3: S3Allow("reports/team/sub/"), console: Console) : Int
  keys = try s3.list()
  console.print("keys=#{keys.size}")
  0
end
"#;
const READ_SOURCE: &str = r#"
module S3Read
use S3

schema Projected
  id: Int
end

fn main(s3: S3Allow("reports/team/sub/"), console: Console) : Int
  rows = try s3.read_parquet("s3://reports/team/sub/object.parquet", as: Projected)
  console.print("rows=#{rows.count()} sum=#{rows.sum(.id)}")
  0
end
"#;

struct Workspace(PathBuf);

impl Workspace {
    fn new(source: &str, policy: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = PathBuf::from(format!(
            "/tmp/dana-step3e-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        fs::write(path.join("case.dana"), source).unwrap();
        fs::write(path.join("dana.policy"), policy).unwrap();
        Self(path)
    }

    fn run(&self, endpoint: &str, addressing: &str, token: Option<&str>, flags: &[&str]) -> Output {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_dana"));
        cmd.current_dir(&self.0)
            .args([
                if flags.contains(&"--dry-run") {
                    "dry-run"
                } else {
                    "run"
                },
                "case.dana",
            ])
            .args(flags.iter().filter(|flag| **flag != "--dry-run"))
            .env("DANA_S3_ENDPOINT", endpoint)
            .env("DANA_S3_ADDRESSING", addressing)
            .env("AWS_REGION", "us-east-1")
            .env("AWS_ACCESS_KEY_ID", ACCESS)
            .env("AWS_SECRET_ACCESS_KEY", SECRET)
            .env_remove("AWS_SESSION_TOKEN");
        if let Some(token) = token {
            cmd.env("AWS_SESSION_TOKEN", token);
        }
        cmd.output().unwrap()
    }
}

impl Drop for Workspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile(src: &str, policy: Option<&str>) -> Result<dana::lower::LoweredProgram, String> {
    let mut sm = SourceMap::new();
    let file = sm.add_file("case.dana", src.to_owned());
    let policy = policy
        .map(|text| parse_policy(file, text))
        .transpose()
        .map_err(|e| format!("{e:?}"))?;
    let module = parse_module(file, src).map_err(|e| format!("{e:?}"))?;
    let checked = check_module(file, module, policy, &sm).map_err(|e| format!("{e:?}"))?;
    lower_program(checked).map_err(|e| format!("{e:?}"))
}

fn assert_success(output: Output) -> String {
    assert!(
        output.status.success(),
        "status={} stdout={} stderr={}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn fixture() -> (Vec<u8>, TableTy) {
    let col = |name: &str, ty| ColSpec {
        name: name.to_owned(),
        ty,
        tags: TagSet::empty(),
        bucketed: false,
        agg_kind: AggKind::Raw,
    };
    let id = col("id", ScalarTy::Int);
    let table = TableVal {
        cols: vec![id.clone(), col("payload", ScalarTy::Text)],
        rows: [1, 2, 90, 91]
            .into_iter()
            .map(|id| TableRow {
                cells: vec![
                    Val::Int(id.into()),
                    Val::Text(format!("{id}:{}", "unprojected".repeat(1024))),
                ],
                group_meta: None,
            })
            .collect(),
    };
    let mut bytes = Vec::new();
    write_parquet_table_to_writer(
        &mut bytes,
        &table,
        ParquetWriteOptions {
            compression: ParquetCompression::Uncompressed,
            row_group_rows: 2,
        },
    )
    .unwrap();
    (
        bytes,
        TableTy {
            cols: vec![id],
            ..TableTy::default()
        },
    )
}

#[derive(Debug)]
struct Request {
    method: String,
    target: String,
    headers: BTreeMap<String, String>,
}

impl Request {
    fn read(tcp: &TcpStream) -> Self {
        let mut input = BufReader::new(tcp);
        let mut line = String::new();
        input.read_line(&mut line).unwrap();
        let mut words = line.split_ascii_whitespace();
        let method = words.next().unwrap().to_owned();
        let target = words.next().unwrap().to_owned();
        assert_eq!(words.next(), Some("HTTP/1.1"));
        let mut headers = BTreeMap::new();
        loop {
            line.clear();
            assert_ne!(input.read_line(&mut line).unwrap(), 0);
            if line == "\r\n" {
                break;
            }
            let (name, value) = line.split_once(':').unwrap();
            assert!(
                headers
                    .insert(name.to_ascii_lowercase(), value.trim().to_owned())
                    .is_none()
            );
        }
        Self {
            method,
            target,
            headers,
        }
    }

    fn verify(&self, host: &str, token: Option<&str>) {
        assert_eq!(self.headers["host"], host);
        assert_eq!(
            self.headers.get("x-amz-security-token").map(String::as_str),
            token
        );
        let date = &self.headers["x-amz-date"];
        assert_eq!(date.len(), 16);
        let day = &date[..8];
        let payload = to_hex_lower(&sha256(&[]));
        assert_eq!(self.headers["x-amz-content-sha256"], payload);
        let mut names = vec!["host", "x-amz-content-sha256", "x-amz-date"];
        if self.headers.contains_key("range") {
            names.splice(1..1, ["if-match", "range"]);
        }
        if token.is_some() {
            names.push("x-amz-security-token");
        }
        let signed = names.join(";");
        let canonical: String = names
            .iter()
            .map(|k| format!("{k}:{}\n", self.headers[*k]))
            .collect();
        let (uri, query) = self.target.split_once('?').unwrap_or((&self.target, ""));
        let canonical = format!(
            "{}\n{uri}\n{query}\n{canonical}\n{signed}\n{payload}",
            self.method
        );
        let scope = format!("{day}/us-east-1/s3/aws4_request");
        let digest = to_hex_lower(&sha256(canonical.as_bytes()));
        let string_to_sign = format!("AWS4-HMAC-SHA256\n{date}\n{scope}\n{digest}");
        let mut signing_key = format!("AWS4{SECRET}").into_bytes();
        for part in [day, "us-east-1", "s3", "aws4_request"] {
            signing_key = hmac_sha256(&signing_key, part.as_bytes()).to_vec();
        }
        let signature = to_hex_lower(&hmac_sha256(&signing_key, string_to_sign.as_bytes()));
        assert_eq!(
            self.headers["authorization"],
            format!(
                "AWS4-HMAC-SHA256 Credential={ACCESS}/{scope}, SignedHeaders={signed}, Signature={signature}"
            )
        );
    }
}

type Mock<T> = (String, thread::JoinHandle<io::Result<Vec<T>>>);
type ByteRange = (usize, usize);

fn mock<T: Send + 'static>(
    count: usize,
    mut respond: impl FnMut(usize, &Request, &mut TcpStream) -> T + Send + 'static,
) -> Mock<T> {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let authority = listener.local_addr().unwrap().to_string();
    listener.set_nonblocking(true).unwrap();
    let server = thread::spawn(move || {
        let mut log = Vec::new();
        for step in 0..count {
            let deadline = Instant::now() + Duration::from_secs(15);
            let mut tcp = loop {
                match listener.accept() {
                    Ok((tcp, _)) => break tcp,
                    Err(e)
                        if e.kind() == std::io::ErrorKind::WouldBlock
                            && Instant::now() < deadline =>
                    {
                        thread::sleep(Duration::from_millis(5))
                    }
                    Err(e) => {
                        return Err(io::Error::new(
                            e.kind(),
                            format!("waiting for request {step}: {e}"),
                        ));
                    }
                }
            };
            tcp.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
            let req = Request::read(&tcp);
            log.push(respond(step, &req, &mut tcp));
        }
        Ok(log)
    });
    (authority, server)
}

fn reply(tcp: &mut TcpStream, status: &str, headers: &str, declared_len: usize, body: &[u8]) {
    write!(
        tcp,
        "HTTP/1.1 {status}\r\nContent-Length: {declared_len}\r\n{headers}Connection: close\r\n\r\n"
    )
    .unwrap();
    tcp.write_all(body).unwrap();
}

fn client(endpoint: &str) -> Client {
    Client {
        endpoint: format!("http://{endpoint}"),
        addressing: Addressing::Path,
        region: "us-east-1".to_owned(),
        credentials: Credentials {
            access_key: ACCESS.to_owned(),
            secret_key: SECRET.to_owned(),
            session_token: None,
        },
    }
}

#[test]
fn signed_pagination_and_addressing() {
    let scope = Scope::parse("reports/team/sub/").unwrap();
    for (addressing, token, uri) in [
        (Addressing::Path, None, "/reports/"),
        (Addressing::VirtualHosted, Some(TOKEN), "/"),
    ] {
        let (endpoint, server) = mock(4, move |step, req, tcp| {
            let i = step % 2;
            let address = tcp.local_addr().unwrap();
            let host = match addressing {
                Addressing::Path => address.to_string(),
                Addressing::VirtualHosted => format!("reports.{address}"),
            };
            req.verify(&host, token);
            assert_eq!(req.method, "GET");
            assert!(!req.headers.contains_key("range"));
            if i == 0 {
                assert_eq!(
                    req.target,
                    format!("{uri}?encoding-type=url&list-type=2&prefix=team%2Fsub%2F")
                );
            } else {
                assert_eq!(
                    req.target,
                    format!(
                        "{uri}?continuation-token=a%2B%2Fb%3D%26%26&encoding-type=url&list-type=2&prefix=team%2Fsub%2F"
                    )
                );
            }
            let xml = if i == 0 {
                "<?xml version=\"1.0\"?><ListBucketResult xmlns=\"urn:s3\"><Contents><Key>team%2Fsub%2Fone%20%26%20two</Key></Contents><EncodingType>url</EncodingType><IsTruncated>true</IsTruncated><NextContinuationToken>a+/b=&amp;&#38;</NextContinuationToken></ListBucketResult>"
            } else {
                "<ListBucketResult><IsTruncated>false</IsTruncated><Contents><Key>team/sub/three&#x2e;parquet</Key></Contents></ListBucketResult>"
            };
            reply(tcp, "200 OK", "", xml.len(), xml.as_bytes());
        });
        let mut client = client(&endpoint);
        client.addressing = addressing;
        client.credentials.session_token = token.map(str::to_owned);
        assert_eq!(
            client.list(scope, "").unwrap(),
            [
                "s3://reports/team/sub/one & two",
                "s3://reports/team/sub/three.parquet"
            ]
        );
        let mode = if matches!(addressing, Addressing::Path) {
            "path"
        } else {
            "virtual"
        };
        let workspace = Workspace::new(LIST_SOURCE, POLICY);
        let stdout = assert_success(workspace.run(&format!("http://{endpoint}"), mode, token, &[]));
        assert_eq!(stdout.trim(), "keys=2");
        assert_eq!(server.join().unwrap().unwrap().len(), 4);
    }
}

fn range_mock(bytes: Vec<u8>, count: usize) -> Mock<Option<ByteRange>> {
    mock(count, move |i, req, tcp| {
        req.verify(&tcp.local_addr().unwrap().to_string(), None);
        assert_eq!(req.target, "/reports/team/sub/object.parquet");
        if i == 0 {
            assert_eq!(req.method, "HEAD");
            assert!(!req.headers.contains_key("range"));
            reply(
                tcp,
                "200 OK",
                &format!("ETag: {ETAG}\r\n"),
                bytes.len(),
                b"",
            );
            return None;
        }
        assert_eq!(req.method, "GET");
        assert_eq!(req.headers["if-match"], ETAG);
        let (start, end) = req.headers["range"]
            .strip_prefix("bytes=")
            .unwrap()
            .split_once('-')
            .unwrap();
        let (start, end) = (
            start.parse::<usize>().unwrap(),
            end.parse::<usize>().unwrap(),
        );
        let payload = &bytes[start..=end];
        reply(
            tcp,
            "206 Partial Content",
            &format!(
                "Content-Range: bytes {start}-{end}/{}\r\nETag: {ETAG}\r\n",
                bytes.len()
            ),
            payload.len(),
            payload,
        );
        Some((start, end))
    })
}

#[test]
fn exact_projected_and_pruned_ranges() {
    let (bytes, table) = fixture();
    let n = bytes.len();
    let footer_len = u32::from_le_bytes(bytes[n - 8..n - 4].try_into().unwrap()) as usize;
    let (endpoint, server) = range_mock(bytes.clone(), 4);
    let client = client(&endpoint);
    let scope = Scope::parse("reports/team/sub/").unwrap();
    let mut reader = client.open(scope, "object.parquet").unwrap();
    assert_eq!(reader.seek(SeekFrom::End(0)).unwrap(), n as u64);
    assert_eq!(reader.read(&mut [0; 8]).unwrap(), 0);
    assert!(reader.seek(SeekFrom::Current(-(n as i64) - 1)).is_err());
    let table = read_parquet_from_s3(
        &mut reader,
        &table,
        2048,
        &[],
        |_, _| true,
        &[ParquetPruning::IntRange {
            column: "id",
            min: 1,
            max: 2,
        }],
    )
    .unwrap()
    .to_table_val();
    assert_eq!(table.rows.len(), 2);
    let log: Vec<_> = server
        .join()
        .unwrap()
        .unwrap()
        .into_iter()
        .flatten()
        .collect();
    assert_eq!(log, [(n - 8, n - 1), (n - 8 - footer_len, n - 9), (4, 36)]);
    assert_eq!(
        log.into_iter()
            .map(|(start, end)| end + 1 - start)
            .sum::<usize>(),
        footer_len + 41
    );

    let workspace = Workspace::new(READ_SOURCE, POLICY);
    let mut engine_logs = Vec::new();
    for flags in [&[][..], &["--oracle"][..]] {
        let (endpoint, server) = range_mock(bytes.clone(), 5);
        let stdout =
            assert_success(workspace.run(&format!("http://{endpoint}"), "path", None, flags));
        assert_eq!(stdout.trim(), "rows=4 sum=184");
        engine_logs.push(server.join().unwrap().unwrap());
    }
    assert_eq!(engine_logs[0], engine_logs[1]);
    assert_eq!(
        engine_logs[0][1..4],
        [
            Some((n - 8, n - 1)),
            Some((n - 8 - footer_len, n - 9)),
            Some((4, 36))
        ]
    );
    let (second_start, second_end) = engine_logs[0][4].unwrap();
    assert_eq!((second_start, second_end), (22598, 22630));
    assert_eq!(
        engine_logs[0]
            .iter()
            .flatten()
            .map(|(start, end)| end + 1 - start)
            .sum::<usize>(),
        370
    );
    assert_eq!(n, 45498);
}

#[test]
fn ignored_range_or_changed_object_is_rejected() {
    for response in ["200 OK", "206 Partial Content"] {
        let (endpoint, server) = mock(2, move |i, req, tcp| {
            if i == 0 {
                reply(tcp, "200 OK", &format!("ETag: {ETAG}\r\n"), 128, b"");
            } else {
                assert_eq!(req.headers["range"], "bytes=0-7");
                if response == "200 OK" {
                    reply(tcp, response, "", 128, b"");
                } else {
                    reply(
                        tcp,
                        response,
                        "Content-Range: bytes 0-7/128\r\nETag: \"different\"\r\n",
                        8,
                        b"12345678",
                    );
                }
            }
        });
        let client = client(&endpoint);
        let mut reader = client
            .open(Scope::parse("reports/team/sub/").unwrap(), "object")
            .unwrap();
        let err = reader.read_exact(&mut [0; 8]).unwrap_err().to_string();
        assert!(
            err.contains("206 range response") || err.contains("object version"),
            "{err}"
        );
        server.join().unwrap().unwrap();
    }
}

#[test]
fn rejects_out_of_scope_listing_pages_and_repeated_tokens() {
    for repeated in [false, true] {
        let (endpoint, server) = mock(if repeated { 2 } else { 1 }, move |_, _, tcp| {
            let xml = if repeated {
                "<ListBucketResult><IsTruncated>true</IsTruncated><NextContinuationToken>more</NextContinuationToken></ListBucketResult>"
            } else {
                "<ListBucketResult><IsTruncated>false</IsTruncated><Contents><Key>team/private/hidden</Key></Contents></ListBucketResult>"
            };
            reply(tcp, "200 OK", "", xml.len(), xml.as_bytes());
        });
        assert!(
            client(&endpoint)
                .list(Scope::parse("reports/team/sub/").unwrap(), "")
                .is_err()
        );
        server.join().unwrap().unwrap();
    }
}

#[test]
fn policy_prefix_operation_and_sensitivity_guards() {
    assert!(compile(LIST_SOURCE, None).is_err());
    assert!(
        compile(
            LIST_SOURCE,
            Some("version 1\nallow s3 \"reports/team/sibling/\" tags []\n")
        )
        .is_err()
    );
    let list_only = "version 1\nallow s3 \"reports/team/\" ops [list] tags []\n";
    let read_only = "version 1\nallow s3 \"reports/team/\" ops [read_parquet] tags []\n";
    assert!(compile(READ_SOURCE, Some(list_only)).is_err());
    assert!(compile(LIST_SOURCE, Some(read_only)).is_err());
    assert!(compile(READ_SOURCE, Some(read_only)).is_ok());
    let request = r#"
module S3Taint

fn inspect(s3: S3Allow("reports/team/sub/"), key: Text [pii]) : Result(List(Text), Text) [pii]
  s3.list(key)
end
"#;
    let diagnostic = compile(request, Some(POLICY)).unwrap_err();
    assert!(
        diagnostic.contains("unauthorized for request sensitivity tags"),
        "{diagnostic}"
    );
    let sensitive = LIST_SOURCE.replace("team/sub/\")", "team/sub/\", allows: [pii])");
    assert!(compile(&sensitive, Some(POLICY)).is_err());
    assert!(
        compile(
            &sensitive,
            Some("version 1\nallow s3 \"reports/team/\" tags [pii]\n")
        )
        .is_ok()
    );

    let cross = READ_SOURCE.replace("reports/team/sub/object", "reports/team/sibling/object");
    assert!(compile(&cross, Some(POLICY)).is_err());
}

#[test]
fn policy_rejects_dynamic_out_of_prefix_keys() {
    let dynamic = READ_SOURCE.replace(
        "  rows = try s3.read_parquet(\"s3://reports/team/sub/object.parquet\",",
        "  path = \"s3://reports/team/sibling/object.parquet\"\n  rows = try s3.read_parquet(path,",
    );
    let workspace = Workspace::new(&dynamic, POLICY);
    let output = workspace.run("http://127.0.0.1:1", "path", None, &[]);
    assert!(!output.status.success());
    let combined = [output.stdout, output.stderr].concat();
    let combined = String::from_utf8_lossy(&combined);
    assert!(
        combined.contains("outside the capability prefix"),
        "{combined}"
    );
}

#[test]
fn dry_run_and_fake_agree_across_engines() {
    let workspace = Workspace::new(READ_SOURCE, POLICY);
    let vm = workspace.run("http://127.0.0.1:1", "path", None, &["--dry-run"]);
    let oracle = workspace.run(
        "http://127.0.0.1:1",
        "path",
        None,
        &["--dry-run", "--oracle"],
    );
    assert_eq!(
        (&vm.status, &vm.stdout, &vm.stderr),
        (&oracle.status, &oracle.stdout, &oracle.stderr)
    );
    assert!(
        String::from_utf8_lossy(&[vm.stdout, vm.stderr].concat()).contains("live S3 I/O disabled")
    );

    let (data, _) = fixture();
    let fake = format!(
        r#"
module S3Fake
use S3

schema Projected
  id: Int
end

test "offline S3"
  s3 = S3.fake("reports/team/sub/", objects: {{"object.parquet": "{}"}})
  keys = try s3.list()
  assert keys.size == 1
  assert keys.first! == "s3://reports/team/sub/object.parquet"
  rows = try s3.read_parquet(keys.first!, as: Projected)
  assert rows.count() == 4
  assert rows.sum(.id) == 184
end
"#,
        to_hex_lower(&data)
    );
    let lowered = compile(&fake, None).unwrap();
    for cfg in [
        RunConfig::default(),
        RunConfig {
            dry_run: true,
            ..RunConfig::default()
        },
    ] {
        let oracle = run_program_tests(&lowered.exec, None, &cfg);
        let vm = run_program_tests_vm(&lowered.exec, None, &cfg, &VmConfig::default());
        assert_eq!(oracle.len(), 1);
        assert_eq!(vm.len(), 1);
        assert!(oracle[0].passed, "{oracle:?}");
        assert!(vm[0].passed, "{vm:?}");
    }
}

#[test]
fn lean_checks_lowered_s3_wire() {
    let source = format!(
        r#"{READ_SOURCE}
test "S3 wire"
  store = S3.fake("reports/team/sub/")
  keys = try store.list()
  assert keys.size == 0
end
"#
    );
    let lowered = compile(&source, Some(POLICY)).unwrap();
    assert_eq!(lowered.formal_tier(), "core-v1.0-lean-verified");
    let workspace = Workspace::new(&source, POLICY);
    let emitted = Command::new(env!("CARGO_BIN_EXE_dana"))
        .current_dir(&workspace.0)
        .args(["run", "case.dana", "--emit-core"])
        .output()
        .unwrap();
    fs::write(
        workspace.0.join("out.core"),
        format!("{}\n", assert_success(emitted).trim_end()),
    )
    .unwrap();
    let formal = Path::new(env!("CARGO_MANIFEST_DIR")).join("formal");
    let danacore = formal.join(".lake/build/bin/danacore");
    if !danacore.is_file() {
        let build = Command::new("lake")
            .current_dir(&formal)
            .args(["build", "danacore"])
            .output()
            .unwrap();
        assert_success(build);
    }
    let check = Command::new(danacore)
        .current_dir(&workspace.0)
        .args(["check", "out.core"])
        .output()
        .unwrap();
    assert_eq!(assert_success(check).trim(), "ok");
}

#[test]
fn rejects_invalid_s3_paths_endpoints_and_xml() {
    for target in ["reports", "REPORTS/team/", "reports/../"] {
        assert!(Scope::parse(target).is_err());
    }
    let scope = Scope::parse("reports/team/sub/").unwrap();
    for key in [
        "../secret",
        "s3://reports",
        "s3://reports/team/sub/../secret",
    ] {
        assert!(scope.key(key).is_err());
    }
    let mut client = client("127.0.0.1:1");
    for endpoint in [
        "missing-scheme",
        "ftp://localhost",
        "http://example.test:80",
        "http://localhost:80/path",
    ] {
        client.endpoint = endpoint.to_owned();
        assert!(client.list(scope, "").is_err());
    }
    assert!(!format!("{client:?}").contains(SECRET));

    for body in [
        &b"<ListBucketResult><IsTruncated>true</IsTruncated></ListBucketResult>"[..],
        b"<ListBucketResult><IsTruncated>maybe</IsTruncated></ListBucketResult>",
        b"<ListBucketResult><IsTruncated>false</IsTruncated><Contents><Key>&oops;</Key></Contents></ListBucketResult>",
        b"<ListBucketResult><IsTruncated>false</IsTruncated><Contents><Key>incomplete",
        b"<ListBucketResult><EncodingType>url</EncodingType><IsTruncated>false</IsTruncated><Contents><Key>%q</Key></Contents></ListBucketResult>",
        b"\xff",
    ] {
        let (endpoint, server) = mock(1, move |_, _, tcp| reply(tcp, "200 OK", "", body.len(), body));
        client.endpoint = format!("http://{endpoint}");
        assert!(client.list(scope, "").is_err());
        server.join().unwrap().unwrap();
    }
}

#[test]
fn s3_reader_uses_imported_schema_header_names() {
    let (bytes, _) = fixture();
    let program = format!(
        r#"module Reader
use S3
use Records as Types

test "read imported schema"
  store = S3.fake("reports/team/sub/", objects: {{"object.parquet": "{}"}})
  rows = try store.read_parquet("s3://reports/team/sub/object.parquet", as: Types.Projected)
  assert rows.sum(.employee_id) == 184
end
"#,
        to_hex_lower(&bytes)
    );
    let workspace = Workspace::new(&program, POLICY);
    fs::write(
        workspace.0.join("records.dana"),
        "module Records\nexpose Projected\nschema Projected\n  employee_id: Int from \"id\"\nend\n",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_dana"))
        .current_dir(&workspace.0)
        .args(["test", "case.dana"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}
