use std::fs;
use std::io::{self, Cursor, Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use dana::attest::{parse_receipt_json, verify_artifact, verify_receipt_signature};
use dana::core::bigint::BigInt;
use dana::core::syntax::{AggKind, ColSpec, Float64, ScalarTy, TableTy, TagSet};
use dana::core::{parse_program, print_report};
use dana::ffi::crypto::Ed25519Keypair;
use dana::formats::arrow_ipc::{
    ArrowCompression, ArrowFraming, read_arrow_bytes, write_arrow_bytes,
};
use dana::formats::crypto::to_hex_lower;
use dana::formats::parquet::{
    ParquetCompression, ParquetPruning, ParquetWriteOptions, read_parquet_bytes_to_vm_table,
    read_parquet_bytes_with_schema, read_parquet_from_reader, write_parquet_table,
    write_parquet_table_to_writer, write_parquet_vm_table_to_writer,
};
use dana::oracle::value::{TableRow, TableVal, Val, val_list_eq};
use dana::oracle::{World, run_program};
use dana::vm::ops::VmTable;
use dana::vm::{VmConfig, run_core_program_vm};

fn col(name: &str, ty: ScalarTy) -> ColSpec {
    ColSpec {
        name: name.to_string(),
        ty,
        tags: TagSet::empty(),
        bucketed: false,
        agg_kind: AggKind::Raw,
    }
}

fn opt(ty: ScalarTy) -> ScalarTy {
    ScalarTy::Option(Box::new(ty))
}

fn some(value: Val) -> Val {
    Val::OptSome(Box::new(value))
}

fn int(n: i64) -> Val {
    Val::Int(BigInt::from(n))
}

fn text(s: &str) -> Val {
    Val::Text(s.to_string())
}

fn float(n: f64) -> Val {
    Val::Float(Float64::from_f64(n))
}

fn table(cols: Vec<ColSpec>, rows: impl IntoIterator<Item = Vec<Val>>) -> TableVal {
    TableVal {
        cols,
        rows: rows
            .into_iter()
            .map(|cells| TableRow {
                cells,
                group_meta: None,
            })
            .collect(),
    }
}

fn schema(cols: Vec<ColSpec>) -> TableTy {
    TableTy {
        cols,
        ..TableTy::default()
    }
}

fn samples(tv: &TableVal) -> Vec<Vec<Val>> {
    tv.rows.iter().map(|row| row.cells.clone()).collect()
}

fn assert_rows(actual: impl AsRef<[Vec<Val>]>, expected: impl AsRef<[Vec<Val>]>) {
    let (actual, expected) = (actual.as_ref(), expected.as_ref());
    assert_eq!(actual.len(), expected.len());
    for (r, (a, b)) in actual.iter().zip(expected).enumerate() {
        assert!(val_list_eq(a, b), "row {r}: {a:?} != {b:?}");
    }
}

fn hex(s: &str) -> Vec<u8> {
    s.split_ascii_whitespace()
        .flat_map(|line| {
            line.as_bytes()
                .as_chunks::<2>()
                .0
                .iter()
                .map(|b| u8::from_str_radix(std::str::from_utf8(b).unwrap(), 16).unwrap())
        })
        .collect()
}

struct Counted {
    data: Cursor<Vec<u8>>,
    read: usize,
    seeks: usize,
}

impl Read for Counted {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let length = self.data.read(buf)?;
        self.read += length;
        Ok(length)
    }
}

impl Seek for Counted {
    fn seek(&mut self, pos: SeekFrom) -> io::Result<u64> {
        self.seeks += 1;
        self.data.seek(pos)
    }
}

#[test]
fn seek_projection_prunes_row_groups_using_unprojected_statistics() {
    let id = col("id", ScalarTy::Int);
    let category = col("category", ScalarTy::Text);
    let optional = col("optional", opt(ScalarTy::Int));
    let tv = table(
        vec![id, category.clone(), optional],
        (0..30).map(|i| {
            vec![
                int(i),
                text(&"same repeated long category".repeat(18)),
                if i < 10 { Val::OptNone } else { some(int(i)) },
            ]
        }),
    );
    let mut bytes = Vec::new();
    let opts = ParquetWriteOptions {
        compression: ParquetCompression::Snappy,
        row_group_rows: 10,
    };
    write_parquet_table_to_writer(&mut bytes, &tv, opts).unwrap();
    let mut reader = Counted {
        data: Cursor::new(bytes),
        read: 0,
        seeks: 0,
    };
    let projection = schema(vec![category]);
    let all = read_parquet_from_reader(&mut reader, &projection, 5, &[], |_, _| true, &[]).unwrap();
    assert_eq!(all.total_rows(), 30);
    let all_bytes = reader.read;
    reader.read = 0;
    let middle = read_parquet_from_reader(
        &mut reader,
        &projection,
        5,
        &[],
        |_, _| true,
        &[
            ParquetPruning::IntRange {
                column: "id",
                min: 14,
                max: 14,
            },
            ParquetPruning::IsNotNull { column: "optional" },
        ],
    )
    .unwrap();
    assert_eq!(middle.total_rows(), 10);
    assert!(reader.read < all_bytes);
    let nulls = read_parquet_from_reader(
        &mut reader,
        &projection,
        5,
        &[],
        |_, _| true,
        &[ParquetPruning::IsNull { column: "optional" }],
    )
    .unwrap();
    assert_eq!(nulls.total_rows(), 10);
    assert!(reader.seeks >= 12);
    let all_cols = schema(tv.cols.clone());
    let boxed =
        read_parquet_bytes_with_schema(reader.data.get_ref(), &all_cols, |_, _| true).unwrap();
    assert_rows(samples(&boxed), samples(&tv));
    let mut vm_bytes = Vec::new();
    let vm = VmTable::from_table_val(&tv, 7);
    write_parquet_vm_table_to_writer(&mut vm_bytes, &vm, opts).unwrap();
    assert_eq!(vm_bytes, *reader.data.get_ref());
}

#[test]
fn parquet_v2_encodings_and_lz4_raw() {
    let bytes = hex(PARQUET_V2);
    let expected = schema(vec![
        col("bools", opt(ScalarTy::Bool)),
        col("ints", opt(ScalarTy::Int)),
        col("lengths", opt(ScalarTy::Text)),
        col("strings", opt(ScalarTy::Text)),
        col("split", opt(ScalarTy::Float)),
    ]);
    let boxed = read_parquet_bytes_with_schema(&bytes, &expected, |_, _| true).unwrap();
    let columnar = read_parquet_bytes_to_vm_table(&bytes, &expected, 2, &[], |_, _| true).unwrap();
    assert_rows(samples(&boxed), samples(&columnar.to_table_val()));
    assert_rows(
        samples(&boxed),
        vec![
            vec![
                some(Val::Bool(true)),
                some(int(1)),
                some(text("joy")),
                some(text("prefix1")),
                some(float(0.25)),
            ],
            vec![
                Val::OptNone,
                some(int(3)),
                some(text("longer")),
                some(text("prefix2")),
                Val::OptNone,
            ],
            vec![
                some(Val::Bool(false)),
                some(int(-8)),
                Val::OptNone,
                some(text("prefix2-3")),
                some(float(-2.75)),
            ],
            vec![
                some(Val::Bool(true)),
                Val::OptNone,
                some(text("")),
                Val::OptNone,
                some(float(0.0)),
            ],
            vec![
                some(Val::Bool(true)),
                some(int(17)),
                some(text("longest")),
                some(text("prefix3")),
                some(float(124.5)),
            ],
        ],
    );
}

#[test]
fn parquet_int96_and_checked_unsigned_in_both_decoders() {
    let bytes = hex(PARQUET_TEMPORAL);
    let t = schema(vec![col("t", ScalarTy::Timestamp)]);
    let tv = read_parquet_bytes_with_schema(&bytes, &t, |_, _| true).unwrap();
    assert_rows(
        samples(&tv),
        [-86_400_000_001i64, 0, 1_000_000].map(|ts| vec![Val::Timestamp(BigInt::from(ts))]),
    );
    let t = schema(vec![col("u", ScalarTy::Int)]);
    assert!(
        read_parquet_bytes_with_schema(&bytes, &t, |_, _| true)
            .unwrap_err()
            .contains("UINT64")
    );
    assert!(
        read_parquet_bytes_to_vm_table(&bytes, &t, 5, &[], |_, _| true)
            .unwrap_err()
            .contains("UINT64")
    );
    let ok = read_parquet_from_reader(&mut Cursor::new(&bytes), &t, 5, &[], |_, _| true, &[])
        .unwrap_err();
    assert!(ok.contains("UINT64"));
}

fn arrow_sample() -> TableVal {
    let cols = vec![
        col("i", ScalarTy::Int),
        col("f", ScalarTy::Float),
        col("d", ScalarTy::Decimal),
        col("b", ScalarTy::Bool),
        col("s", opt(ScalarTy::Text)),
        col("date", ScalarTy::Date),
        col("ts", ScalarTy::Timestamp),
        col("bytes", ScalarTy::Bytes),
    ];
    table(
        cols,
        (0..41i64).map(|i| {
            vec![
                int(i - 20),
                float(i as f64 / 8.0),
                Val::Decimal(BigInt::from(i128::from(i - 18) << 72)),
                Val::Bool(i % 2 == 0),
                if i % 3 == 1 {
                    Val::OptNone
                } else {
                    some(text("明細 💡"))
                },
                Val::Date(BigInt::from(i - 25)),
                Val::Timestamp(BigInt::from(i * 1_000_001 - 27)),
                Val::Bytes(vec![0, 255, i as u8]),
            ]
        }),
    )
}

#[test]
fn arrow_round_trip_file_and_stream_with_compression() {
    let source = arrow_sample();
    let mut vm = VmTable::from_table_val(&source, 6);
    vm.batches[0].selection = Some(vec![4, 0, 1, 2]);
    let expected = samples(&vm.to_table_val());
    for framing in [ArrowFraming::File, ArrowFraming::Stream] {
        for codec in [
            ArrowCompression::Uncompressed,
            ArrowCompression::Lz4,
            ArrowCompression::Zstd,
        ] {
            let bytes = write_arrow_bytes(&vm, framing, codec).unwrap();
            let decoded = read_arrow_bytes(&bytes, Some(&schema(source.cols.clone()))).unwrap();
            assert_rows(samples(&decoded.to_table_val()), &expected);
            assert_eq!(decoded.cols, source.cols);
            let projected = schema(vec![source.cols[4].clone(), source.cols[0].clone()]);
            let subset = read_arrow_bytes(&bytes, Some(&projected)).unwrap();
            assert_rows(
                samples(&subset.to_table_val()),
                expected
                    .iter()
                    .map(|row| vec![row[4].clone(), row[0].clone()])
                    .collect::<Vec<_>>(),
            );
            assert!(read_arrow_bytes(&bytes[..bytes.len() - 5], None).is_err());
        }
    }
}

#[test]
fn arrow_dictionary_batch_and_signed_index_decoding() {
    let bytes = hex(ARROW_DICTIONARY);
    let decoded = read_arrow_bytes(&bytes, None).unwrap();
    assert_eq!(decoded.cols, vec![col("color", opt(ScalarTy::Text))]);
    assert_rows(
        samples(&decoded.to_table_val()),
        vec![
            vec![some(text("violet"))],
            vec![Val::OptNone],
            vec![some(text("cyan"))],
            vec![some(text("violet"))],
        ],
    );
    assert!(read_arrow_bytes(&bytes, Some(&schema(vec![col("color", ScalarTy::Text)]))).is_err());
}

struct Temp(PathBuf);

impl Temp {
    fn new() -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = PathBuf::from(format!("/tmp/dana-step3c-{}-{n}", std::process::id()));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn dana(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_dana"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap()
}

fn success(result: Output) -> Vec<u8> {
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    result.stdout
}

#[test]
fn parquet_disk_write_preserves_destination_on_encoding_failure() {
    let dir = Temp::new();
    let path = dir.0.join("destination.parquet");
    let prior = table(vec![col("a", ScalarTy::Int)], [vec![int(4)]]);
    write_parquet_table(&path, &prior, ParquetCompression::Uncompressed).unwrap();
    let bytes = fs::read(&path).unwrap();
    let bad = table(vec![col("a", ScalarTy::Int)], [vec![text("invalid")]]);
    assert!(write_parquet_table(&path, &bad, ParquetCompression::Uncompressed).is_err());
    assert_eq!(fs::read(&path).unwrap(), bytes);
    assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 1);
}

#[test]
fn q_arrow_output_preserves_redaction() {
    let dir = Temp::new();
    fs::write(
        dir.0.join("source.csv"),
        "id,email\n1,alice@dept.edu\n2,bob@dept.edu\n",
    )
    .unwrap();
    let bytes = success(dana(
        &dir.0,
        &["q", "--from", "source.csv", "--format", "arrow"],
    ));
    let decoded = read_arrow_bytes(&bytes, None).unwrap().to_table_val();
    assert_eq!(decoded.rows.len(), 2);
    for row in decoded.rows {
        assert!(!format!("{:?}", row.cells).contains("@dept.edu"));
        assert!(format!("{:?}", row.cells).contains("[REDACTED:pii]"));
    }
}

#[test]
fn arrow_surface_cli_core_and_live_engine_parity_with_attestation() {
    let dir = Temp::new();
    let key = Ed25519Keypair::generate().unwrap();
    let pubkey = to_hex_lower(&key.public_key_bytes());
    fs::write(dir.0.join("key"), to_hex_lower(&key.secret_seed_bytes())).unwrap();
    fs::write(
        dir.0.join("dana.policy"),
        "version 1\nallow export \"out/\" tags [pii, ferpa]\n",
    )
    .unwrap();
    let input = table(
        vec![col("id", ScalarTy::Int), col("email", ScalarTy::Text)],
        [
            vec![int(1), text("student@example.com")],
            vec![int(2), text("student2@example.com")],
        ],
    );
    let vm = VmTable::from_table_val(&input, 1);
    fs::write(
        dir.0.join("input.arrow"),
        write_arrow_bytes(&vm, ArrowFraming::Stream, ArrowCompression::Zstd).unwrap(),
    )
    .unwrap();
    let program = r#"module ArrowExport
schema Data
  id: Int [ferpa] where . > 0
  email: Text [pii]
end
fn main(files: ReadFiles, out: WriteFiles("out/", allows: [pii, ferpa])) : Result(Int, Text)
  tbl = try files.read_arrow("input.arrow", as: Data)
  try out.write_private("data.arrow", tbl, format: :arrow)
  try out.write_arrow("other.arrow", tbl)
  Ok(0)
end
"#;
    fs::write(dir.0.join("program.dana"), program).unwrap();
    let blocked = dana(&dir.0, &["run", "program.dana"]);
    assert!(!blocked.status.success());
    assert!(!dir.0.join("out/data.arrow").exists());
    let wire = success(dana(&dir.0, &["run", "--emit-core", "program.dana"]));
    let wire_text = format!("{}\n", std::str::from_utf8(&wire).unwrap().trim_end());
    assert!(wire_text.contains("read-arrow") && wire_text.contains("write-arrow"));
    let core = parse_program(&wire_text).unwrap();
    let boxed = run_program(100_000, &core, World::default()).unwrap();
    let vector =
        run_core_program_vm(100_000, &core, World::default(), &VmConfig::default()).unwrap();
    assert_eq!(print_report(&boxed), print_report(&vector));
    fs::write(dir.0.join("program.core"), wire_text).unwrap();
    let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("formal/.lake/build/bin/danacore");
    if !lean.exists() {
        assert!(
            Command::new("make")
                .arg("formal")
                .status()
                .unwrap()
                .success()
        );
    }
    let file = dir.0.join("program.core");
    assert_eq!(
        success(
            Command::new(&lean)
                .arg("check")
                .arg(&file)
                .output()
                .unwrap()
        ),
        b"ok\n"
    );
    let lean_result = Command::new(lean).arg("run").arg(&file).output().unwrap();
    assert_eq!(
        String::from_utf8(lean_result.stdout).unwrap().trim(),
        print_report(&boxed).trim()
    );
    let artifact = dir.0.join("out/data.arrow");
    for extra in [None, Some("--oracle")] {
        let mut args = vec![
            "run",
            "--attest",
            "--attest-key",
            "key",
            "--allow-export",
            "pii,ferpa",
            "--json",
        ];
        args.extend(extra);
        args.push("program.dana");
        let output = success(dana(&dir.0, &args));
        assert!(String::from_utf8_lossy(&output).contains("core-v1.0-lean-verified"));
        let bytes = fs::read(&artifact).unwrap();
        let actual = read_arrow_bytes(&bytes, None).unwrap().to_table_val();
        assert_rows(samples(&actual), samples(&input));
        let sidecar = dir.0.join("out/data.arrow.sig");
        let receipt = parse_receipt_json(&fs::read_to_string(&sidecar).unwrap()).unwrap();
        verify_receipt_signature(&receipt, Some(&pubkey)).unwrap();
        assert_eq!(
            receipt,
            verify_artifact(&artifact, Some(&pubkey)).unwrap().receipt
        );
        #[cfg(unix)]
        for path in [&sidecar, &artifact] {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(
                fs::metadata(path).unwrap().permissions().mode() & 0o777,
                0o600
            );
        }
    }
    let illegal = program.replace("allows: [pii, ferpa]", "allows: [pii]");
    fs::write(dir.0.join("illegal.dana"), illegal).unwrap();
    assert!(!dana(&dir.0, &["check", "illegal.dana"]).status.success());
}

#[test]
fn pyarrow_interoperates_when_installed() -> io::Result<()> {
    let python = std::env::var_os("DANA_STEP3C_PYTHON").unwrap_or_else(|| "python3".into());
    let probe = Command::new(&python).args(["-c", "import importlib.util; raise SystemExit(0 if importlib.util.find_spec('pyarrow') else 42)"]).status();
    match probe {
        Ok(status) if status.code() == Some(42) => {
            eprintln!("pyarrow unavailable");
            return Ok(());
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            eprintln!("python unavailable");
            return Ok(());
        }
        Ok(status) => assert!(status.success()),
        Err(e) => return Err(e),
    }
    let dir = Temp::new();
    let tv = arrow_sample();
    let vm = VmTable::from_table_val(&tv, 7);
    for framing in [ArrowFraming::File, ArrowFraming::Stream] {
        for codec in [
            ArrowCompression::Uncompressed,
            ArrowCompression::Lz4,
            ArrowCompression::Zstd,
        ] {
            let filename = dir.0.join(format!("{framing:?}-{codec:?}.arrow"));
            fs::write(&filename, write_arrow_bytes(&vm, framing, codec).unwrap()).unwrap();
        }
    }
    let pq = table(
        vec![col("label", ScalarTy::Text), col("id", ScalarTy::Int)],
        (0..80).map(|i| vec![text(&"purple lampshade".repeat(7)), int(i)]),
    );
    let mut bytes = Vec::new();
    write_parquet_table_to_writer(
        &mut bytes,
        &pq,
        ParquetWriteOptions {
            compression: ParquetCompression::Snappy,
            row_group_rows: 40,
        },
    )
    .unwrap();
    fs::write(dir.0.join("dana.parquet"), bytes).unwrap();
    success(
        Command::new(&python)
            .current_dir(&dir.0)
            .args([
                "-c",
                r#"
from pathlib import Path
import pyarrow as pa
import pyarrow.parquet as pq
for file in Path('.').glob('*.arrow'):
    open_ipc = pa.ipc.open_file if file.name.startswith('File') else pa.ipc.open_stream
    table = open_ipc(file).read_all()
    assert table['i'].to_pylist() == list(range(-20, 21))
    assert table['s'].to_pylist() == [None if i % 3 == 1 else '明細 💡' for i in range(41)]
    assert table['b'].to_pylist() == [i % 2 == 0 for i in range(41)]
p = pq.ParquetFile('dana.parquet')
assert 'RLE_DICTIONARY' in p.metadata.row_group(0).column(0).encodings
assert p.metadata.row_group(1).column(1).statistics.min == 40
assert p.read()['id'].to_pylist() == list(range(80))
t = pa.table({'name': pa.array(['x'*500, None, 'y'*600], type=pa.large_string()),
              'float': pa.array([0.25, 0.5, -1], type=pa.float32())})
for compression in ['lz4', 'zstd']:
    with pa.ipc.new_stream('py-' + compression + '.ipc', t.schema,
         options=pa.ipc.IpcWriteOptions(compression=compression)) as writer:
        writer.write_table(t)
"#,
            ])
            .output()
            .unwrap(),
    );
    for codec in ["lz4", "zstd"] {
        let data = fs::read(dir.0.join(format!("py-{codec}.ipc"))).unwrap();
        let table = read_arrow_bytes(&data, None).unwrap().to_table_val();
        assert_rows(
            samples(&table),
            vec![
                vec![some(text(&"x".repeat(500))), some(float(0.25))],
                vec![Val::OptNone, some(float(0.5))],
                vec![some(text(&"y".repeat(600))), some(float(-1.0))],
            ],
        );
    }
    Ok(())
}

const PARQUET_V2: &str = "
504152311506151015105c150a1502150a150615041500121c18010118010016022801011801001111000000031d0200
0000030d1506157815345c150a1502150a150a15041500111c180811000000000000001808f8ffffffffffffff160228
0811000000000000001808f8ffffffffffffff11110000000317ef800204040215060000000d40020001001450000000
00001506155815485c150a1502150a150c15041500111c360228076c6f6e6765737418001111000000031bd980010404
060b04000000090d000100f0016a6f796c6f6e6765726c6f6e676573741506157215545c150a1502150a150e15041500
111c360228077072656669783318077072656669783111110000000317c6800104040001030000001700010000160020
0e0b16002678011600b070726566697831322d33331506154415225c150a1502150a151215041500111c180800000000
00205f40180800000000000006c0160228080000000000205f40180800000000000006c01111000000031d1f00010003
9020d006005f3fc000401504196c35001806736368656d61150a00150025021805626f6f6c7300150425021804696e74
7300150c250218076c656e6774687325004c1c000000150c25021807737472696e677325004c1c000000150a25021805
73706c697400160a191c195c26001c1500191506191805626f6f6c73150e160a1660166026083c180101180100160228
0101180100111100191c150015061502003c29061926020800000026001c15041925060a191804696e7473150e160a16
800216bc0126683c180811000000000000001808f8ffffffffffffff1602280811000000000000001808f8ffffffffff
ffff111100191c1500150a1502003c29061926020800000026001c150c1925060c1918076c656e67746873150e160a16
a60116960126a4023c360228076c6f6e676573741800111100191c1500150c1502003c16201906192602080000002600
1c150c1925060e191807737472696e6773150e160a16ce0116b00126ba033c3602280770726566697833180770726566
697831111100191c1500150e1502003c163c19061926020800000026001c150a1925061219180573706c6974150e160a
16cc0116aa0126ea043c18080000000000205f40180800000000000006c0160228080000000000205f40180800000000
000006c0111100191c150015121502003c29061926020800000016a007160a2608168c06002820706172717565742d63
70702d6172726f772076657273696f6e2032362e302e31195c1c00001c00001c00001c00001c0000002f020000504152
31
";

const PARQUET_TEMPORAL: &str = "
504152311504153015344c15041500120000185c18fc4e91944e00008a3d250000000000000000008c3d25001506150a
150a5c150415001504151015041500121c00000004010103021504152015244c15041500120000103c0e000000000000
00ffffffffffffff7f1506150a150a5c150415001504151015041500121c36002808ffffffffffffff7f18080e000000
000000001111000000040101030215041518151c4c150215001200000c2c00ca9a3b000000008c3d25001506150a150a
5c150215001502151015041500121c00000002010102001504151015144c15021500120000081cffffffffffffffff15
06150a150a5c150215001502151015041500121c36002808ffffffffffffffff1808ffffffffffffffff111100000002
010102001504193c35001806736368656d61150400150625021801740015042502180175251c4cac1340120000001606
192c192c26001c150619350006101918017415021604168601168a0126582608292c1504150015020015001510150200
3c29061926000400000026001c15041935000610191801751502160416a60116aa0126d2012692011c36002808ffffff
ffffffff7f18080e00000000000000111100192c15041500150200150015101502003c29061926000400000016ac0216
04260816b40200192c26001c150619350006101918017415021602166e167226f40226bc02292c150415001502001500
15101502003c29061926000200000026001c150419350006101918017515021602169601169a0126de0326ae031c3600
2808ffffffffffffffff1808ffffffffffffffff111100192c15041500150200150015101502003c2906192600020000
00168402160226bc02168c02002820706172717565742d6370702d6172726f772076657273696f6e2032362e302e3119
2c1c00001c0000008401000050415231
";

const ARROW_DICTIONARY: &str = "
4152524f57310000ffffffff900000001000000000000a000c000600050008000a0000000001040004000000b8ffffff
040000000100000014000000100018000800060007000c00100014001000000000000105140000004400000020000000
040000000000000005000000636f6c6f720000000800080000000400080000000c00000008000c000800070008000000
00000001100000000400040004000000ffffffffb800000014000000000000000c0018000600050008000c000c000000
0002040018000000500000000000000000000000080008000000040008000000100000000c001c001000040008000c00
0c000000580000001c000000140000000200000000000000000000000400040004000000030000000000000000000000
000000000000000000000000000000002300000000000000280000000000000021000000000000000000000001000000
020000000000000000000000000000000c0000000000000004224d186040820c00008000000000060000000a00000000
00000000000000000a0000000000000004224d186040820a00008076696f6c65746379616e0000000000000000000000
ffffffff9800000014000000000000000c0018000600050008000c000c000000000304001c0000003800000000000000
000000000c001c001000040008000c000c000000480000001c0000001400000004000000000000000000000004000400
04000000020000000000000000000000180000000000000018000000000000001f000000000000000000000001000000
04000000000000000100000000000000010000000000000004224d18604082010000800d000000000800000000000000
04224d186040820800008000000000010000000000000000ffffffff00000000100000000c001400060008000c001000
0c000000000004004c000000280000000400000001000000b001000000000000a0000000000000003800000000000000
0000000001000000a000000000000000c000000000000000500000000000000000000000b8ffffff0400000001000000
14000000100018000800060007000c001000140010000000000001051400000044000000200000000400000000000000
05000000636f6c6f720000000800080000000400080000000c00000008000c0008000700080000000000000110000000
0400040004000000d80000004152524f5731
";
