//! Step 2.2 Differential Surface E2E Suite:
//! Surface `.dana` -> Core IR v1.0 Lowering -> `Lean danacore` == `Rust Oracle` == `Vectorized VM` == `SQLite Pushdown`.
//!
//! Generates 2,100 deterministic surface Dana programs across 11 feature families plus
//! the 19 verified corpus/benchmark scripts (`examples/*.dana`, `examples/wts/*.dana`,
//! `benchmarks/*.dana`) and asserts total Core IR v1.0 lowering (`core-v1.0-lean-verified`),
//! canonical wire parity, and execution parity across all engines.

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

use dana::base::{SourceMap, render_diagnostic};
use dana::check::{check_module_with_lock, parse_policy};
use dana::core::{
    Policy, Program, ScalarTy, TagSet, check_program, parse_program, print_program, print_report,
};
use dana::db::SqlDialect;
use dana::db::schema_lock::{LockedCol, LockedDb, LockedTable, SchemaLockFile};
use dana::ffi::sqlite::{SqliteConn, SqliteOpenMode};
use dana::lower::lower_program;
use dana::oracle::{ExitStatus, World, run_program};
use dana::plan::optimize_program;
use dana::runtime::{RunConfig, RunResult, run_exec_program, run_program_tests};
use dana::vm::{VmConfig, run_core_program_vm, run_exec_program_vm};

type TestResult<T = ()> = Result<T, String>;

static LEAN_BIN: OnceLock<PathBuf> = OnceLock::new();
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

// ---------------------------------------------------------------------------
// Deterministic SplitMix64 PRNG
// ---------------------------------------------------------------------------

struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn gen_range(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            0
        } else {
            (self.next_u64() as usize) % bound
        }
    }

    fn pick<'a, T>(&mut self, pool: &'a [T]) -> &'a T {
        &pool[self.gen_range(pool.len())]
    }
}

// ---------------------------------------------------------------------------
// Lean & Temp File Harness
// ---------------------------------------------------------------------------

fn lean_danacore_bin() -> &'static Path {
    LEAN_BIN.get_or_init(|| {
        let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let bin = manifest_dir.join("formal/.lake/build/bin/danacore");
        if bin.exists() {
            return bin;
        }
        let formal_dir = manifest_dir.join("formal");
        let home = std::env::var("HOME").unwrap_or_default();
        let cur_path = std::env::var("PATH").unwrap_or_default();
        let full_path = format!("{home}/.elan/bin:/opt/elan/bin:{cur_path}");
        let status = Command::new("lake")
            .args(["build", "DanaCore", "danacore"])
            .current_dir(&formal_dir)
            .env("PATH", full_path)
            .status();
        let ok = status.as_ref().is_ok_and(|s| s.success());
        assert!(
            ok && bin.exists(),
            "`lake build DanaCore danacore` failed ({status:?}); run `make formal` first"
        );
        bin
    })
}

struct TempFile {
    path: PathBuf,
}

impl TempFile {
    fn new(prefix: &str, ext: &str, content: &str) -> Result<Self, String> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("dana_surf_{prefix}_{pid}_{id}.{ext}"));
        fs::write(&path, content).map_err(|e| format!("write {}: {e}", path.display()))?;
        Ok(Self { path })
    }

    fn as_str(&self) -> Result<&str, String> {
        self.path
            .to_str()
            .ok_or_else(|| format!("non-utf8 temp path: {}", self.path.display()))
    }
}

impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

struct CmdOutput {
    code: i32,
    stdout: String,
    stderr: String,
}

fn run_cmd(bin: &Path, args: &[&str]) -> Result<CmdOutput, String> {
    let out = Command::new(bin)
        .args(args)
        .output()
        .map_err(|e| format!("failed to run {}: {e}", bin.display()))?;
    Ok(CmdOutput {
        code: out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    })
}

struct SurfaceCase {
    label: String,
    src: String,
    allow_export: Vec<String>,
    fuel: usize,
}

fn compile_surface_to_core(
    label: &str,
    src: &str,
    policy: Option<&Policy>,
    schema_lock: Option<&SchemaLockFile>,
) -> Result<(dana::lower::LoweredProgram, Program), String> {
    let mut sm = SourceMap::new();
    let fid = sm.add_file(format!("{label}.dana"), src.to_string());
    let module = dana::syntax::parse_module(fid, src).map_err(|d| {
        format!(
            "[{label}] parse failed:\n{}\nsrc:\n{src}",
            render_diagnostic(&d, &sm)
        )
    })?;
    let checked =
        check_module_with_lock(fid, module, policy.cloned(), &sm, schema_lock).map_err(|ds| {
            let msgs: String = ds.iter().map(|d| render_diagnostic(d, &sm)).collect();
            format!("[{label}] check failed:\n{msgs}\nsrc:\n{src}")
        })?;
    let lowered = lower_program(checked).map_err(|d| {
        format!(
            "[{label}] lower failed:\n{}\nsrc:\n{src}",
            render_diagnostic(&d, &sm)
        )
    })?;
    let Some(core) = lowered.verified_core.clone() else {
        return Err(format!(
            "[{label}] missing verified Core IR v1.0 ({:?})\nsrc:\n{src}",
            lowered.outside_core_reason
        ));
    };
    check_program(&core)
        .map_err(|e| format!("[{label}] check_program rejected Core IR: {e}\nsrc:\n{src}"))?;
    Ok((lowered, core))
}

fn verify_case_engines(case: &SurfaceCase) -> Result<(), String> {
    let (lowered, core) = compile_surface_to_core(&case.label, &case.src, None, None)?;
    let wire = print_program(&core);
    let reparsed = parse_program(&wire)
        .map_err(|e| format!("[{}] wire reparse error: {e}\nwire:\n{wire}", case.label))?;
    assert_eq!(
        print_program(&reparsed),
        wire,
        "[{}] canonical wire roundtrip mismatch",
        case.label
    );

    let (opt_core, _) = optimize_program(&core);
    check_program(&opt_core)
        .map_err(|e| format!("[{}] optimized core failed check_program: {e}", case.label))?;

    let mut world = World::default();
    if !case.allow_export.is_empty() {
        world.runtime_allow_export = TagSet::of_list(case.allow_export.clone());
    }

    let oracle_rep = run_program(case.fuel, &core, world.clone())
        .map_err(|e| format!("[{}] oracle runtime error: {e:?}", case.label))?;
    let oracle_wire = print_report(&oracle_rep);

    let vm_configs = [
        (
            "vm_seq_unopt",
            &core,
            VmConfig {
                batch_size: 4,
                parallel_threshold_rows: usize::MAX,
                max_threads: Some(1),
                optimize: false,
                ..VmConfig::default()
            },
        ),
        (
            "vm_seq_opt",
            &opt_core,
            VmConfig {
                batch_size: 4,
                parallel_threshold_rows: usize::MAX,
                max_threads: Some(1),
                ..VmConfig::default()
            },
        ),
        (
            "vm_par_opt",
            &opt_core,
            VmConfig {
                batch_size: 4,
                parallel_threshold_rows: 2,
                max_threads: Some(4),
                ..VmConfig::default()
            },
        ),
    ];

    for (vm_name, prog_ref, cfg) in vm_configs {
        let vm_rep = run_core_program_vm(case.fuel, prog_ref, world.clone(), &cfg)
            .map_err(|e| format!("[{}] {vm_name} runtime error: {e:?}", case.label))?;
        let vm_wire = print_report(&vm_rep);
        assert_eq!(
            vm_wire, oracle_wire,
            "[{}] Oracle vs {vm_name} report mismatch!\nsrc:\n{}",
            case.label, case.src
        );
    }

    // Surface `exec` engine check against `core` oracle report
    let exec_res = run_exec_program(
        &lowered.exec,
        &RunConfig {
            allow_export: TagSet::of_list(case.allow_export.clone()),
            fuel: case.fuel,
            ..RunConfig::default()
        },
    );
    match (&oracle_rep.status, exec_res) {
        (ExitStatus::Ok, RunResult::Ok { stdout, .. }) => {
            assert_eq!(
                stdout, oracle_rep.stdout,
                "[{}] exec stdout mismatch vs core oracle",
                case.label
            );
        }
        (ExitStatus::Stopped, RunResult::Stopped { stdout, .. }) => {
            assert_eq!(
                stdout, oracle_rep.stdout,
                "[{}] exec stopped stdout mismatch vs core oracle",
                case.label
            );
        }
        (ExitStatus::Failed, RunResult::Failed { .. }) => {}
        (o, e) => {
            return Err(format!(
                "[{}] exec status ({e:?}) != core oracle ({o:?})\nsrc:\n{}",
                case.label, case.src
            ));
        }
    }

    // Spec tests inside generated programs must execute identically without error
    let outcomes = run_program_tests(&lowered.exec, None, &RunConfig::default());
    for o in outcomes {
        if !o.passed && !case.label.contains("expect_stop") {
            return Err(format!(
                "[{}] generated test `{}` failed: {:?}\nsrc:\n{}",
                case.label, o.name, o.message, case.src
            ));
        }
    }

    // Lean `danacore` check (+ `run` when enabled)
    let tmp = TempFile::new(&case.label, "core", &wire)?;
    let path_str = tmp.as_str()?;
    let lean = lean_danacore_bin();
    let l_chk = run_cmd(lean, &["check", path_str])?;
    assert_eq!(
        l_chk.code, 0,
        "[{}] danacore check failed: {}\nwire:\n{wire}",
        case.label, l_chk.stderr
    );
    assert_eq!(
        l_chk.stdout.trim(),
        "ok",
        "[{}] danacore check unexpected stdout: {}",
        case.label,
        l_chk.stdout
    );

    let fuel_s = case.fuel.to_string();
    let ae_joined = case.allow_export.join(",");
    let mut args = vec!["run", path_str, "--fuel", &fuel_s];
    if !case.allow_export.is_empty() {
        args.push("--allow-export");
        args.push(&ae_joined);
    }
    let l_run = run_cmd(lean, &args)?;
    let expected_code = match oracle_rep.status {
        ExitStatus::Ok => 0,
        ExitStatus::Stopped | ExitStatus::Failed => 1,
    };
    assert_eq!(
        l_run.code, expected_code,
        "[{}] danacore run exit mismatch (stderr={})\nsrc:\n{}",
        case.label, l_run.stderr, case.src
    );
    assert_eq!(
        l_run.stdout, oracle_wire,
        "[{}] danacore run report mismatch vs Rust oracle!\nsrc:\n{}\nwire:\n{wire}",
        case.label, case.src
    );

    Ok(())
}

// ---------------------------------------------------------------------------
// Surface Generator Families (11 families, 2,100 cases)
// ---------------------------------------------------------------------------

fn gen_scalars(rng: &mut SplitMix64, count: usize) -> Vec<SurfaceCase> {
    let mut out = Vec::with_capacity(count);
    let ints = [-12, -3, -1, 0, 1, 2, 5, 11, 25, 42];
    let ops = ["+", "-", "*"];
    for i in 0..count {
        let a = *rng.pick(&ints);
        let b = *rng.pick(&ints);
        let c = *rng.pick(&[1, 2, 3, 5, 7]);
        let op = *rng.pick(&ops);
        let kind = i % 5;
        let src = match kind {
            0 => format!(
                "module Scalars{i}\n\nfn calc(x: Int, y: Int) : Int\n  ((x {op} y) * 2) - ({c})\nend\n\nfn main(console: Console) : Int\n  v = calc({a}, {b})\n  console.print(\"v=#{{v.abs}}\")\n  0\nend\n"
            ),
            1 => {
                let d_a = *rng.pick(&["12.50", "-3.25", "0.00", "100.10", "7.45"]);
                let d_b = *rng.pick(&["2.50", "1.25", "0.50", "-4.00"]);
                format!(
                    "module Scalars{i}\n\nfn main(console: Console) : Int\n  d = ({d_a} + {d_b}).round(1)\n  ci = d.ceil\n  fl = d.floor\n  ti = d.trunc\n  cl = ci.clamp(0, 50)\n  console.print(\"d=#{{d}}:#{{ci}}:#{{fl}}:#{{ti}}:#{{cl}}\")\n  0\nend\n"
                )
            }
            2 => {
                let fa = *rng.pick(&["1.5", "-2.25", "0.0", "9.75"]);
                let fb = *rng.pick(&["2.0", "0.5", "4.0"]);
                format!(
                    "module Scalars{i}\n\nfn main(console: Console) : Int\n  var fa: Float = {fa}\n  var fb: Float = {fb}\n  f = ((fa + fb) / 2.0).round_to(0.5)\n  r = f.round(2)\n  console.print(\"f=#{{(r * 100.0).to_int}}\")\n  0\nend\n"
                )
            }
            3 => {
                let denom = if i % 15 == 3 { 0 } else { c };
                format!(
                    "module Scalars{i}\n\nfn main(console: Console) : Int\n  q = {a} / {denom}\n  r = {a} % {c}\n  console.print(\"q=#{{q}} r=#{{r}}\")\n  0\nend\n"
                )
            }
            _ => format!(
                "module Scalars{i}\n\nfn main(console: Console) : Int\n  flag = ({a} < {b}) or ({c} == 5 and not ({a} == 0))\n  console.print(\"b=#{{flag}}\")\n  0\nend\n"
            ),
        };
        out.push(SurfaceCase {
            label: format!("scalar_{i}"),
            src,
            allow_export: Vec::new(),
            fuel: 8192,
        });
    }
    out
}

fn gen_strings(rng: &mut SplitMix64, count: usize) -> Vec<SurfaceCase> {
    let mut out = Vec::with_capacity(count);
    let raw_pool = [
        "  Alice_101  ",
        "bob-smith",
        "CHARLIE",
        "dana-lang-core",
        "12345",
        "  -42  ",
        "3.14",
        "2026-05-01",
    ];
    for i in 0..count {
        let s = *rng.pick(&raw_pool);
        let needle = *rng.pick(&["li", "a", "-", "42"]);
        let src = match i % 4 {
            0 => format!(
                "module Str{i}\n\nfn main(console: Console) : Int\n  t = \"{s}\".trim.ascii_lowercase\n  u = \"{s}\".trim.upper\n  c = t.contains?(\"{needle}\")\n  sw = t.starts_with?(\"a\")\n  ew = t.ends_with?(\"1\")\n  console.print(\"#{{t}}|#{{u}}|#{{c}}|#{{sw}}|#{{ew}}\")\n  0\nend\n"
            ),
            1 => format!(
                "module Str{i}\n\nfn main(console: Console) : Int\n  sl = \"{s}\".trim.slice(0, 3)\n  j = [sl, \"end\"].join(\"-\")\n  n = j.len\n  console.print(\"#{{j}}:#{{n}}\")\n  0\nend\n"
            ),
            2 => format!(
                "module Str{i}\n\nfn main(console: Console) : Int\n  pi = \"{s}\".try_parse_int ?? -999\n  pd = \"{s}\".try_parse_decimal ?? 0.00\n  console.print(\"#{{pi}}:#{{pd}}\")\n  0\nend\n"
            ),
            _ => format!(
                "module Str{i}\n\nfn main(console: Console) : Int\n  d = \"{s}\".try_parse_date\n  lbl = case d\n    Some(x): \"#{{x.year}}\"\n    None: \"bad\"\n  end\n  console.print(lbl)\n  0\nend\n"
            ),
        };
        out.push(SurfaceCase {
            label: format!("str_{i}"),
            src,
            allow_export: Vec::new(),
            fuel: 8192,
        });
    }
    out
}

fn gen_option_result(rng: &mut SplitMix64, count: usize) -> Vec<SurfaceCase> {
    let mut out = Vec::with_capacity(count);
    let vals = [-5, 0, 1, 7, 19, 100];
    for i in 0..count {
        let a = *rng.pick(&vals);
        let b = *rng.pick(&vals);
        let use_none = i % 3 == 0;
        let use_err = i % 4 == 1;
        let opt_arg = if use_none {
            "none".to_string()
        } else {
            format!("Some({a})")
        };
        let res_arg = if use_err {
            "Error(\"nope\")".to_string()
        } else {
            format!("Ok({b})")
        };
        let src = format!(
            "module OptRes{i}\n\nfn add_opt(x: Int?, y: Int) : Int?\n  v = x.or_return(none)\n  Some(v + y)\nend\n\nfn step_res(r: Result(Int, Text), d: Int) : Result(Int, Text)\n  v = try r\n  if v < 0: Error(\"neg\") else: Ok(v + d)\nend\n\nfn main(console: Console) : Int\n  var inp: Int? = {opt_arg}\n  o = add_opt(inp, {b}) ?? -1\n  same = (inp != none)\n  r = step_res({res_arg}, {a})\n  s = case r\n    Ok(n): \"ok:#{{n}}\"\n    Error(m): \"err:#{{m}}\"\n  end\n  console.print(\"#{{o}}|#{{same}}|#{{s}}\")\n  0\nend\n"
        );
        out.push(SurfaceCase {
            label: format!("optres_{i}"),
            src,
            allow_export: Vec::new(),
            fuel: 8192,
        });
    }
    out
}

fn gen_adt_case(rng: &mut SplitMix64, count: usize) -> Vec<SurfaceCase> {
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let k = *rng.pick(&[0, 1, 2, 3, 7, 15]);
        let w = *rng.pick(&[2, 4, 8]);
        let tag = *rng.pick(&["alpha", "beta", "gamma"]);
        let ctor_expr = match i % 3 {
            0 => format!("Circle({k})"),
            1 => format!("Rect({k}, {w})"),
            _ => "Empty".to_string(),
        };
        let src = format!(
            "module Adt{i}\n\nenum Shape\n  Empty\n  Circle(radius: Int)\n  Rect(w: Int, h: Int)\nend\n\nfn area_score(s: Shape) : Int\n  case s\n    Empty: 0\n    Circle(0): 1\n    Circle(r): r * r\n    Rect(x, y): x * y\n  end\nend\n\nfn inspect_pair(p: (Int, Text), xs: List(Int)) : Int\n  a = case p\n    (0, _): 10\n    (n, \"beta\"): n + 20\n    (n, _): n\n  end\n  b = case xs\n    []: 0\n    [h, t]: h + t\n    _: 99\n  end\n  a + b\nend\n\nfn main(console: Console) : Int\n  s1 = area_score({ctor_expr})\n  s2 = inspect_pair(({k}, \"{tag}\"), [{k}, {w}])\n  console.print(\"#{{s1}}:#{{s2}}\")\n  0\nend\n"
        );
        out.push(SurfaceCase {
            label: format!("adt_{i}"),
            src,
            allow_export: Vec::new(),
            fuel: 8192,
        });
    }
    out
}

fn gen_loops(rng: &mut SplitMix64, count: usize) -> Vec<SurfaceCase> {
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let limit = *rng.pick(&[1, 3, 5, 8, 12]);
        let skip = *rng.pick(&[1, 2, 4]);
        let brk = *rng.pick(&[4, 7, 20]);
        let mode = i % 3;
        let src = match mode {
            0 => format!(
                "module Loop{i}\n\nfn sum_filtered(xs: List(Int)) : Int\n  var acc = 0\n  for x in xs\n    continue if x == {skip}\n    break if x == {brk}\n    acc = acc + x\n  end\n  acc\nend\n\nfn main(console: Console) : Int\n  r = sum_filtered([0, 1, 2, 3, 4, 5, {limit}])\n  console.print(\"#{{r}}\")\n  0\nend\n"
            ),
            1 => format!(
                "module Loop{i}\n\nfn countdown(n: Int) : Int\n  var k = n\n  var total = 1\n  while k > 0\n    return total + 100 if k == {brk}\n    total = total + k\n    k = k - 1\n  end\n  total\nend\n\nfn main(console: Console) : Int\n  r = countdown({limit})\n  console.print(\"#{{r}}\")\n  0\nend\n"
            ),
            _ => format!(
                "module Loop{i}\n\nfn scan_list(xs: List(Int)) : Int\n  var best = 0\n  for v in xs\n    if v > best\n      best = v\n    end\n  end\n  best\nend\n\nfn main(console: Console) : Int\n  r = scan_list([{limit}, {skip}, {brk}, 3])\n  console.print(\"#{{r}}\")\n  0\nend\n"
            ),
        };
        out.push(SurfaceCase {
            label: format!("loop_{i}"),
            src,
            allow_export: Vec::new(),
            fuel: 16384,
        });
    }
    out
}

fn gen_closures(rng: &mut SplitMix64, count: usize) -> Vec<SurfaceCase> {
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let base = *rng.pick(&[1, 3, 5, 10]);
        let mult = *rng.pick(&[2, 3, -1]);
        let thresh = *rng.pick(&[0, 5, 12]);
        let src = format!(
            "module Clos{i}\n\nfn add_k(x: Int, k: Int) : Int\n  x + k\nend\n\nfn main(console: Console) : Int\n  k = {base}\n  scale = fn(z)\n    (z * {mult}) + k\n  end\n  pred = fn(z)\n    z >= {thresh}\n  end\n  comb = fn(acc, z)\n    acc + z\n  end\n  var tot = 0\n  for x in [1, 2, 3, 4, 5]\n    sv = x |> scale()\n    if pred(sv)\n      tot = comb(tot, sv)\n    end\n  end\n  res = tot |> add_k(7)\n  console.print(\"#{{res}}\")\n  0\nend\n"
        );
        out.push(SurfaceCase {
            label: format!("clos_{i}"),
            src,
            allow_export: Vec::new(),
            fuel: 16384,
        });
    }
    out
}

fn gen_rel_transforms(rng: &mut SplitMix64, count: usize) -> Vec<SurfaceCase> {
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let cut = *rng.pick(&[5, 10, 20]);
        let take_n = *rng.pick(&[1, 2, 3, 5]);
        let op_kind = i % 5;
        let pipeline = match op_kind {
            0 => format!(
                "|> where(.score >= {cut} and .dept.in?([\"eng\", \"ops\"]))\n    |> derive(adj: .score + 5, band: bucket(.score, cuts: [10, 25], labels: [\"low\", \"mid\", \"high\"]))\n    |> select(.id, .dept, .adj, .band)\n    |> sort_by(desc(.adj), asc(.id))\n    |> limit({take_n})"
            ),
            1 => "|> derive(dept2: coarsen(.dept, allow: [\"eng\", \"ops\"], other: \"other\"))\n    |> rename(dept_norm: .dept2)\n    |> drop(.notes)\n    |> distinct()\n    |> sort_by(asc(.id))"
                .to_string(),
            2 => "|> sort_by(asc(.id), desc(.score))\n    |> dedupe_by(.dept, keep: :last)\n    |> sort_by(asc(.id))"
                .to_string(),
            3 => "|> fill_gaps(.day, every: 1.days, over: [], fill: {dept: \"none\", score: 0, notes: \"-\"})\n    |> sort_by(asc(.day))"
                .to_string(),
            _ => "|> select(.id, .dept, .score)\n    |> derive(tag_ok: .score > 0)\n    |> sort_by(asc(.id))"
                .to_string(),
        };
        let table_blk = if op_kind == 3 {
            "  t = table\n    | day        | dept  | score | notes |\n    | 2026-01-01 | \"eng\" | 10    | \"a\"   |\n    | 2026-01-03 | \"ops\" | 25    | \"b\"   |\n  end"
        } else {
            "  t = table\n    | id | dept   | score | notes |\n    | 1  | \"eng\"  | 12    | \"ok\"  |\n    | 2  | \"ops\"  | 30    | \"hi\"  |\n    | 3  | \"eng\"  | 8     | \"lo\"  |\n    | 4  | \"hr\"   | 22    | \"na\"  |\n  end"
        };
        let src = format!(
            "module RelTr{i}\n\nfn main(console: Console) : Int\n{table_blk}\n  res = t\n    {pipeline}\n  console.print(\"rows=#{{res.count()}}\")\n  0\nend\n"
        );
        out.push(SurfaceCase {
            label: format!("reltr_{i}"),
            src,
            allow_export: Vec::new(),
            fuel: 16384,
        });
    }
    out
}

fn gen_summarize(rng: &mut SplitMix64, count: usize) -> Vec<SurfaceCase> {
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let k_min = *rng.pick(&[5, 6]);
        let cell_min = *rng.pick(&[2, 3, 5]);
        let seed = *rng.pick(&[7, 42, 99]);
        let suffix = match i % 5 {
            0 => "|> group_by(.dept)\n    |> summarize(cnt: count(), hi: count_if(.score >= 15.0), uniq: count_distinct(.uid), tot: sum(.score), avg: mean(.score), mn: min(.score), mx: max(.score))\n    |> derive(span: (.mx ?? 0.0) - (.mn ?? 0.0))\n    |> sort_by(asc(.dept))"
                .to_string(),
            1 => "|> group_by(.dept)\n    |> summarize(med: median(.score), sd: stddev(.score), vr: variance(.score), f: first(.score), l: last(.score))\n    |> sort_by(asc(.dept))"
                .to_string(),
            2 => format!(
                "|> group_by(.dept)\n    |> summarize(n: count_distinct(.uid), tot: sum(.score))\n    |> suppress_small_groups(min: {k_min}, distinct_by: .uid)\n    |> sort_by(asc(.dept))"
            ),
            3 => format!(
                "|> group_by(.dept)\n    |> summarize(n: count_distinct(.uid), tot: sum(.score))\n    |> suppress_small_groups(min: {k_min}, distinct_by: .uid, mode: :mask)\n    |> sort_by(asc(.dept))"
            ),
            _ => format!(
                "|> suppress_small_cells(by: [.dept], min: {cell_min}, distinct_by: .uid)\n    |> shuffle(seed: {seed})\n    |> sort_by(asc(.uid))"
            ),
        };
        let src = format!(
            "module Sum{i}\n\nfn main(console: Console) : Int\n  t = table\n    | uid | dept  | score |\n    | 1   | \"eng\" | 10.0  |\n    | 2   | \"eng\" | 20.0  |\n    | 3   | \"eng\" | 30.0  |\n    | 4   | \"eng\" | 40.0  |\n    | 5   | \"eng\" | 50.0  |\n    | 6   | \"ops\" | 15.0  |\n    | 7   | \"ops\" | 25.0  |\n  end\n  res = t\n    {suffix}\n  console.print(\"n=#{{res.count()}}\")\n  0\nend\n"
        );
        out.push(SurfaceCase {
            label: format!("sum_{i}"),
            src,
            allow_export: Vec::new(),
            fuel: 16384,
        });
    }
    out
}

fn gen_joins_windows(rng: &mut SplitMix64, count: usize) -> Vec<SurfaceCase> {
    let mut out = Vec::with_capacity(count);
    let joins = [
        "join_one(r, on: .uid)",
        "join_many_to_one(r, on: .uid, suffixes: (\"_l\", \"_r\"))",
        "join_many(r, on: .uid)",
        "left_join_one(r, on: .uid)",
        "left_join_many_to_one(r, on: .uid, suffixes: (\"_l\", \"_r\"))",
        "semi_join(r, on: .uid)",
        "anti_join(r, on: .uid)",
    ];
    for i in 0..count {
        let src = match i % 4 {
            0 => {
                let j = *rng.pick(&joins);
                format!(
                    "module JW{i}\n\nfn main(console: Console) : Int\n  l = table\n    | uid | dept  |\n    | 1   | \"eng\" |\n    | 2   | \"ops\" |\n    | 3   | \"hr\"  |\n  end\n  r = table\n    | uid | bonus |\n    | 1   | 100   |\n    | 2   | 200   |\n  end\n  joined = l |> {j}\n  console.print(\"j=#{{joined.count()}}\")\n  0\nend\n"
                )
            }
            1 => format!(
                "module JW{i}\n\nfn main(console: Console) : Int\n  rows = table\n    | dept  | step | val  |\n    | \"eng\" | 1    | 10.0 |\n    | \"eng\" | 2    | 20.0 |\n    | \"eng\" | 3    | 30.0 |\n    | \"ops\" | 1    | 5.0  |\n  end\n  w = rows\n    |> window(rn: row_number(), rk: rank(.val), prev: lag(.val, 1), nxt: lead(.val, 1), rsum: running_sum(.val), ravg: rolling_mean(.val, rows: 2), over: [.dept], order: .step)\n  console.print(\"w=#{{w.count()}}\")\n  0\nend\n"
            ),
            2 => format!(
                "module JW{i}\n\nfn main(console: Console) : Int\n  long_t = table\n    | k | col  | v   |\n    | 1 | \"Q1\" | 10  |\n    | 1 | \"Q2\" | 20  |\n  end\n  wide = long_t |> pivot_wider(names_from: .col, values_from: .v, columns: [\"Q1\", \"Q2\"], fill: 0)\n  back = wide |> pivot_longer(cols: [.Q1, .Q2], names_to: \"q\", values_to: \"amt\")\n  console.print(\"pw=#{{wide.count()}}:#{{back.count()}}\")\n  0\nend\n"
            ),
            _ => format!(
                "module JW{i}\nuse Console\n\nfn main(console: Console) : Int\n  rows = table\n    | r     | c    | v   |\n    | \"eng\" | \"Q1\" | 10  |\n    | \"eng\" | \"Q2\" | 20  |\n    | \"ops\" | \"Q1\" | 5   |\n  end\n  ct = rows |> crosstab(rows: .r, cols: .c, values: .v, fill: 0)\n  console.print(\"#{{ct}}\")\n  0\nend\n\ntest \"crosstab print_table {i}\"\n  c = Console.fake()\n  rows = table\n    | r     | c    | v   |\n    | \"eng\" | \"Q1\" | 10  |\n    | \"ops\" | \"Q2\" | 5   |\n  end\n  ct = rows |> crosstab(rows: .r, cols: .c, values: .v, fill: 0)\n  c.print_table(ct)\n  assert c.printed_tables.len == 1\nend\n"
            ),
        };
        out.push(SurfaceCase {
            label: format!("jw_{i}"),
            src,
            allow_export: Vec::new(),
            fuel: 16384,
        });
    }
    out
}

fn gen_privacy_specs(rng: &mut SplitMix64, count: usize) -> Vec<SurfaceCase> {
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let thresh = *rng.pick(&[10, 50, 90]);
        let (src, allow) = match i % 3 {
            0 => (
                format!(
                    "module Priv{i}\n\nschema Person\n  id: Int [pii]\n  score: Int\nend\n\nfn emit_person(p: Table(Person), console: Console(allows: [pii])) : Int\n  flag = if p.first!.id == 1: 1 else: 0\n  console.print(\"f=#{{flag}} s=#{{p.first!.score}}\")\n  0\nend\n\nfn main(console: Console(allows: [pii])) : Int\n  p = table\n    | id | score |\n    | 1  | 40    |\n    | 2  | 95    |\n  end\n  emit_person(p, console)\nend\n"
                ),
                vec!["pii".to_string()],
            ),
            1 => (
                format!(
                    "module Priv{i}\n\nschema SecretVal\n  v: Int [pii]\nend\n\nfn check_val(p: Table(SecretVal), dec: Declassify(allows: [pii])) : Int\n  dec.approve(p.first!.v, reason: \"public aggregate threshold audit\")\nend\n\nfn main(console: Console, dec: Declassify(allows: [pii])) : Int\n  p = table\n    | v        |\n    | {thresh} |\n  end\n  pub = check_val(p, dec)\n  console.print(\"pub=#{{pub}}\")\n  0\nend\n"
                ),
                Vec::new(),
            ),
            _ => (
                format!(
                    "module Priv{i}\nuse Args\nuse Files\nuse Console\n\nfn main(console: Console) : Int\n  console.print(\"ok\")\n  0\nend\n\ntest \"fake args and files {i}\"\n  a = Args.of([\"--flag\"])\n  fs = Files.in_memory({{\"in.txt\": \"val={thresh}\"}})\n  c = Console.fake()\n  _rf = fs\n  c.print(\"#{{a.first ?? \"none\"}}\")\n  assert c.printed_lines.len == 1\nend\n"
                ),
                Vec::new(),
            ),
        };
        out.push(SurfaceCase {
            label: format!("priv_{i}"),
            src,
            allow_export: allow,
            fuel: 8192,
        });
    }
    out
}

fn verify_sqlite_pushdown_family(rng: &mut SplitMix64, count: usize) -> Result<usize, String> {
    let db_file = TempFile::new("pushdown", "sqlite", "")?;
    let db_path = db_file.path.clone();
    {
        let db_str = db_file.as_str()?;
        let conn = SqliteConn::open(db_str, SqliteOpenMode::ReadWriteCreate)
            .map_err(|e| format!("sqlite open: {e}"))?;
        conn.execute_batch(
            "CREATE TABLE orders (id INTEGER PRIMARY KEY, uid INTEGER NOT NULL, dept TEXT NOT NULL, amount INTEGER NOT NULL);
             CREATE TABLE users (uid INTEGER PRIMARY KEY, tier TEXT NOT NULL);
             INSERT INTO orders VALUES (1, 10, 'eng', 120), (2, 10, 'eng', 80), (3, 10, 'eng', 40),
                                       (4, 20, 'ops', 200), (5, 20, 'ops', 50), (6, 30, 'hr', 90);
             INSERT INTO users VALUES (10, 'gold'), (20, 'silver'), (30, 'bronze');",
        )
        .map_err(|e| format!("sqlite seed: {e}"))?;
    }

    let lock = SchemaLockFile {
        version: 1,
        dbs: vec![LockedDb {
            name: "Shop".to_string(),
            dialect: SqlDialect::Sqlite,
            tables: vec![
                LockedTable {
                    name: "orders".to_string(),
                    cols: vec![
                        LockedCol {
                            name: "id".to_string(),
                            ty: ScalarTy::Int,
                            nullable: false,
                            pk: true,
                            tags: TagSet::empty(),
                        },
                        LockedCol {
                            name: "uid".to_string(),
                            ty: ScalarTy::Int,
                            nullable: false,
                            pk: false,
                            tags: TagSet::empty(),
                        },
                        LockedCol {
                            name: "dept".to_string(),
                            ty: ScalarTy::Text,
                            nullable: false,
                            pk: false,
                            tags: TagSet::empty(),
                        },
                        LockedCol {
                            name: "amount".to_string(),
                            ty: ScalarTy::Int,
                            nullable: false,
                            pk: false,
                            tags: TagSet::empty(),
                        },
                    ],
                },
                LockedTable {
                    name: "users".to_string(),
                    cols: vec![
                        LockedCol {
                            name: "uid".to_string(),
                            ty: ScalarTy::Int,
                            nullable: false,
                            pk: true,
                            tags: TagSet::empty(),
                        },
                        LockedCol {
                            name: "tier".to_string(),
                            ty: ScalarTy::Text,
                            nullable: false,
                            pk: false,
                            tags: TagSet::empty(),
                        },
                    ],
                },
            ],
        }],
    };
    let mut db_bindings = HashMap::new();
    db_bindings.insert(
        "Shop".to_string(),
        format!("sqlite://{}", db_path.display()),
    );

    let mut twin_cases = Vec::with_capacity(count);
    for i in 0..count {
        let min_amt = *rng.pick(&[0, 50, 85, 100]);
        let limit_n = *rng.pick(&[1, 2, 3, 10]);
        let body = match i % 5 {
            0 => format!(
                "  res = orders\n    |> where(.amount >= {min_amt})\n    |> derive(bonus: .amount * 2)\n    |> select(.id, .dept, .bonus)\n    |> sort_by(asc(.id))\n    |> limit({limit_n})"
            ),
            1 => format!(
                "  res = orders\n    |> where(.amount > {min_amt})\n    |> group_by(.dept)\n    |> summarize(cnt: count(), tot: sum(.amount), mx: max(.amount))\n    |> sort_by(asc(.dept))"
            ),
            2 => format!(
                "  res = orders\n    |> where(.amount >= {min_amt})\n    |> join_many_to_one(users, on: .uid)\n    |> select(.id, .dept, .tier, .amount)\n    |> sort_by(asc(.id))\n    |> limit({limit_n})"
            ),
            3 => format!(
                "  res = orders\n    |> semi_join(users, on: .uid)\n    |> derive(norm_dept: coarsen(.dept, allow: [\"eng\", \"ops\"], other: \"other\"))\n    |> sort_by(asc(.id))\n    |> limit({limit_n})"
            ),
            _ => format!(
                "  res = orders\n    |> where(.amount >= {min_amt})\n    |> suppress_small_cells(by: [.dept], min: 2, distinct_by: .uid)\n    |> sort_by(asc(.id))"
            ),
        };

        let header = "schema Orders\n  id: Int\n  uid: Int\n  dept: Text\n  amount: Int\nend\n\nschema Users\n  uid: Int\n  tier: Text\nend\n\nfn run_pipe(orders: Table(Orders), users: Table(Users))\n";
        let footer = "\n  res\nend\n";

        let db_src = format!(
            "module PushDb{i}\n\n{header}{body}{footer}\nfn main(db: ReadDB(Shop), console: Console) : Int\n  out = run_pipe(db.table(Orders), db.table(Users))\n  console.print(\"rows=#{{out.count()}}\")\n  if out.count() > 0\n    console.print(\"ok=true\")\n  end\n  0\nend\n"
        );
        let mem_src = format!(
            "module PushMem{i}\n\n{header}{body}{footer}\nfn main(console: Console) : Int\n  orders = table\n    | id | uid | dept  | amount |\n    | 1  | 10  | \"eng\" | 120    |\n    | 2  | 10  | \"eng\" | 80     |\n    | 3  | 10  | \"eng\" | 40     |\n    | 4  | 20  | \"ops\" | 200    |\n    | 5  | 20  | \"ops\" | 50     |\n    | 6  | 30  | \"hr\"  | 90     |\n  end\n  users = table\n    | uid | tier     |\n    | 10  | \"gold\"   |\n    | 20  | \"silver\" |\n    | 30  | \"bronze\" |\n  end\n  out = run_pipe(orders, users)\n  console.print(\"rows=#{{out.count()}}\")\n  if out.count() > 0\n    console.print(\"ok=true\")\n  end\n  0\nend\n"
        );

        let (lowered_db, _) =
            compile_surface_to_core(&format!("push_db_{i}"), &db_src, None, Some(&lock))?;
        let db_cfg = RunConfig {
            db_bindings: db_bindings.clone(),
            schema_lock: Some(lock.clone()),
            ..RunConfig::default()
        };
        let db_run = run_exec_program(&lowered_db.exec, &db_cfg);
        let RunResult::Ok {
            stdout: db_stdout, ..
        } = db_run
        else {
            return Err(format!("push_db_{i} sqlite run failed: {db_run:?}"));
        };
        let db_vm_run = run_exec_program_vm(&lowered_db.exec, &db_cfg, &VmConfig::default());
        let RunResult::Ok {
            stdout: db_vm_stdout,
            ..
        } = db_vm_run
        else {
            return Err(format!("push_db_{i} sqlite VM run failed: {db_vm_run:?}"));
        };

        let (_, core_mem) =
            compile_surface_to_core(&format!("push_mem_{i}"), &mem_src, None, None)?;
        let oracle_mem = run_program(16384, &core_mem, World::default())
            .map_err(|e| format!("push_mem_{i} oracle err: {e:?}"))?;
        assert_eq!(
            db_stdout, oracle_mem.stdout,
            "[push_{i}] SQLite pushdown vs Core oracle mismatch!\n{db_src}"
        );
        assert_eq!(
            db_vm_stdout, oracle_mem.stdout,
            "[push_{i}] SQLite VM pushdown vs Core oracle mismatch!\n{db_src}"
        );

        twin_cases.push(SurfaceCase {
            label: format!("push_{i}"),
            src: mem_src,
            allow_export: Vec::new(),
            fuel: 16384,
        });
    }

    run_cases_parallel(&twin_cases)?;
    Ok(twin_cases.len())
}

fn run_cases_parallel(cases: &[SurfaceCase]) -> Result<(), String> {
    let workers = 8usize.min(cases.len().max(1));
    let next_idx = AtomicU64::new(0);
    let results: Vec<Result<(), String>> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(workers);
        for _ in 0..workers {
            handles.push(s.spawn(|| -> Result<(), String> {
                loop {
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed) as usize;
                    let Some(c) = cases.get(idx) else {
                        break Ok(());
                    };
                    verify_case_engines(c)?;
                }
            }));
        }
        handles
            .into_iter()
            .map(|h| match h.join() {
                Ok(res) => res,
                Err(_) => Err("worker thread panicked".to_string()),
            })
            .collect()
    });
    for r in results {
        r?;
    }
    Ok(())
}

#[test]
fn differential_surface_e2e_2000_plus_cases() -> TestResult {
    let mut rng = SplitMix64::new(0xDA1A_50EF_2026_1202);
    let mut cases = Vec::with_capacity(1925);
    cases.extend(gen_scalars(&mut rng, 200));
    cases.extend(gen_strings(&mut rng, 200));
    cases.extend(gen_option_result(&mut rng, 200));
    cases.extend(gen_adt_case(&mut rng, 200));
    cases.extend(gen_loops(&mut rng, 200));
    cases.extend(gen_closures(&mut rng, 200));
    cases.extend(gen_rel_transforms(&mut rng, 200));
    cases.extend(gen_summarize(&mut rng, 200));
    cases.extend(gen_joins_windows(&mut rng, 175));
    cases.extend(gen_privacy_specs(&mut rng, 150));
    assert_eq!(cases.len(), 1925);

    run_cases_parallel(&cases)?;
    let sqlite_count = verify_sqlite_pushdown_family(&mut rng, 175)?;
    assert_eq!(cases.len() + sqlite_count, 2100);
    Ok(())
}

#[test]
fn differential_asof_join_agrees_with_lean() -> TestResult {
    verify_case_engines(&SurfaceCase {
        label: "asof_join".into(),
        src: r##"
module AsOfCoreParity

fn main(console: Console)
  queries = table
    | ts         | id |
    | 2026-01-05 | 1  |
    | 2026-01-02 | 2  |
    | none       | 3  |
  end
  events = table
    | ts         | payload |
    | 2026-01-03 | 30      |
    | 2026-01-01 | 10      |
    | 2026-01-01 | 11      |
    | none       | 100     |
  end
  backward = queries |> asof_join(events, on: .ts)
  forward = queries |> asof_join(events, on: .ts, direction: :forward)
  for row in backward
    console.print("#{row.id}=#{row.payload ?? 0}")
  end
  for row in forward
    console.print("#{row.id}=#{row.payload ?? 0}")
  end
end
"##
        .into(),
        allow_export: Vec::new(),
        fuel: 16384,
    })
}

#[test]
fn differential_outer_joins_and_string_aggregation_agree_with_lean() -> TestResult {
    verify_case_engines(&SurfaceCase {
        label: "outer_joins_and_string_aggregation".into(),
        src: r##"
module RelationalCoreParity

fn main(console: Console)
  left = table
    | id | region |
    | 1 | "N" |
    | 2 | "S" |
  end
  right = table
    | id | label |
    | 1 | "b" |
    | 1 | "a" |
    | 3 | none |
  end

  for row in left |> left_join_many(right, on: .id)
    console.print("#{row.id} #{row.region} #{row.label ?? "-"}")
  end
  for row in left |> full_join(right, on: .id)
    console.print("#{row.id ?? -1} #{row.region ?? "-"} #{row.label ?? "-"}")
  end
  for row in left |> cross_join(right |> select(.label))
    console.print("#{row.id} #{row.region} #{row.label ?? "-"}")
  end
  for row in left |> union_by_name(right)
    console.print("#{row.id} #{row.region ?? "-"} #{row.label ?? "-"}")
  end
  for row in right |> group_by(.id) |> summarize(labels: string_agg(.label, sep: ", "))
    console.print("#{row.id} #{row.labels ?? "-"}")
  end
end
"##
        .into(),
        allow_export: Vec::new(),
        fuel: 16384,
    })
}

#[test]
fn differential_unnest_agrees_with_lean() -> TestResult {
    verify_case_engines(&SurfaceCase {
        label: "unnest".into(),
        src: r##"
module UnnestCoreParity

fn main(console: Console)
  delimited = table
    | id | value |
    | 1 | "a::::b::" |
    | 2 | none |
  end
  for row in delimited |> unnest_split(.value, sep: "::")
    console.print("#{row.id}=#{row.value}")
  end

  arrays = table
    | id | value |
    | 3 | "[\"text\\n\",1e-02,null,{\"b\":2,\"a\":[0]}]" |
    | 4 | "[2,]" |
    | 5 | none |
  end
  for row in arrays |> unnest_json_array(.value)
    console.print("#{row.id}=#{row.value}")
  end
end
"##
        .into(),
        allow_export: Vec::new(),
        fuel: 16384,
    })
}

#[test]
fn differential_all_19_corpus_and_benchmark_files_agree_with_lean() -> TestResult {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let mut scripts: Vec<PathBuf> = Vec::new();
    for dir in ["examples", "examples/wts", "benchmarks"] {
        let entries = fs::read_dir(root.join(dir)).map_err(|e| format!("read_dir {dir}: {e}"))?;
        for ent in entries {
            let path = ent.map_err(|e| e.to_string())?.path();
            if path.extension().and_then(|e| e.to_str()) == Some("dana") {
                scripts.push(path);
            }
        }
    }
    scripts.sort();
    assert_eq!(scripts.len(), 19, "expected 13 examples + 6 benchmarks");

    let lean = lean_danacore_bin();
    for path in &scripts {
        let dir = path
            .parent()
            .ok_or_else(|| format!("missing parent for {}", path.display()))?;
        let policy_path = dir.join("dana.policy");
        let policy = if policy_path.exists() {
            let mut sm = SourceMap::new();
            let psrc = fs::read_to_string(&policy_path).map_err(|e| e.to_string())?;
            let pid = sm.add_file(policy_path.display().to_string(), psrc.clone());
            let pol = parse_policy(pid, &psrc)
                .map_err(|e| format!("{}: {e:?}", policy_path.display()))?;
            Some(pol)
        } else {
            None
        };
        let src = fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
        let label = path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("script");
        let (lowered, core) = compile_surface_to_core(label, &src, policy.as_ref(), None)?;
        assert_eq!(lowered.formal_tier(), "core-v1.0-lean-verified");

        let wire = print_program(&core);
        let tmp = TempFile::new(label, "core", &wire)?;
        let l_chk = run_cmd(lean, &["check", tmp.as_str()?])?;
        assert_eq!(
            l_chk.code,
            0,
            "{}: danacore check failed: {}",
            path.display(),
            l_chk.stderr
        );
        assert_eq!(
            l_chk.stdout.trim(),
            "ok",
            "{}: unexpected danacore output",
            path.display()
        );

        // Check `examples/` + `examples/wts/` inline test blocks pass
        if !path.to_string_lossy().contains("benchmarks") {
            let outcomes = run_program_tests(
                &lowered.exec,
                None,
                &RunConfig {
                    work_dir: Some(dir.to_path_buf()),
                    ..RunConfig::default()
                },
            );
            for o in outcomes {
                assert!(
                    o.passed,
                    "{} test `{}` failed: {:?}",
                    path.display(),
                    o.name,
                    o.message
                );
            }
        }
    }
    Ok(())
}
