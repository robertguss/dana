#![forbid(unsafe_code)]
use super::release_and_authz::{ann, append_plan, db_source, fld};
use super::{TempDir, base_request, repo_root};
use dana_core::ir::{check::bottom, *};
use std::{fs, path::PathBuf, process::Command};

type TestResult = std::result::Result<(), Box<dyn std::error::Error>>;

fn check_observer_parity(
    req: &Request,
    cmd: &str,
    clearance: Option<&str>,
    expect_checked: bool,
    want_contains: &[&str],
) -> TestResult {
    if expect_checked {
        assert_eq!(
            check::check_detailed(&req.program, Some(&req.context)),
            Ok(()),
            "test request must pass IR check"
        );
    }
    let dir = TempDir::new("obs_parity")?;
    let path = dir.join("req.sexpr");
    fs::write(&path, encode(req))?;
    let lean_bin = repo_root().join("formal/.lake/build/bin/danacore");
    let oracle_bin = PathBuf::from(env!("CARGO_BIN_EXE_dana-oracle"));
    let mut outputs = Vec::new();
    for bin in [&lean_bin, &oracle_bin] {
        let mut command = Command::new(bin);
        command.arg(cmd).arg("--det-handle");
        if let Some(c) = clearance {
            command.arg("--clearance").arg(c);
        }
        command.arg(&path);
        let out = command.output()?;
        assert!(
            out.status.success(),
            "{} {cmd} failed: stdout={} stderr={}",
            bin.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        outputs.push(String::from_utf8_lossy(&out.stdout).into_owned());
    }
    assert_eq!(
        outputs[0], outputs[1],
        "Lean vs Rust observer mismatch for {cmd} (clearance={clearance:?})"
    );
    for needle in want_contains {
        assert!(
            outputs[0].contains(needle),
            "expected {needle:?} in {}",
            outputs[0]
        );
    }
    Ok(())
}

#[test]
fn observer_parity_public_untrusted_handles_canonical_order_and_failure() -> TestResult {
    let untrusted = Label {
        tags: Vec::new(),
        trust: Trust::Untrusted,
    };
    let (mut s0, mut t0) = db_source(
        "s",
        "t",
        0,
        vec![
            ("id", ScalarTy::required(Base::Int), bottom()),
            ("msg", ScalarTy::optional(Base::Text), untrusted.clone()),
            ("raw", ScalarTy::required(Base::Bytes), untrusted.clone()),
        ],
        vec![vec!["id".into()]],
    );
    t0.order = untrusted;
    t0.outcome = t0.all();
    s0.ty.1 = t0.clone();

    let mut req = base_request()?;
    req.program.sources = vec![s0];
    req.program.plans = vec![Plan(t0.clone(), Op::Read(0, Arm::Ok))];
    req.program.sinks = vec![Sink {
        name: "out".into(),
        plan: 0,
        ty: SinkTy(Destination::Stdout, t0, Vec::new()),
    }];
    req.context.grants = vec![Grant::AllowRead(
        Target::Db("db".into(), "t".into()),
        Vec::new(),
    )];
    req.live.inputs = vec![Input::RowsInput(
        0,
        vec![
            Record::Row(vec![
                Value(ScalarTy::required(Base::Int), Payload::Int(2)),
                Value(ScalarTy::optional(Base::Text), Payload::None),
                Value(
                    ScalarTy::required(Base::Bytes),
                    Payload::Bytes(vec![0xab, 0xcd]),
                ),
            ]),
            Record::Row(vec![
                Value(ScalarTy::required(Base::Int), Payload::Int(1)),
                Value(ScalarTy::optional(Base::Text), Payload::Text("hi".into())),
                Value(ScalarTy::required(Base::Bytes), Payload::Bytes(vec![0x01])),
            ]),
        ],
    )];

    check_observer_parity(
        &req,
        "observe",
        None,
        true,
        &[
            "(success ((0 (",
            "[UNTRUSTED_DET:len=2:hex=6869]",
            "[UNTRUSTED_DET:len=2:hex=abcd]",
            "none",
        ],
    )?;

    let (se, te) = db_source(
        "s",
        "t",
        0,
        vec![("x", ScalarTy::required(Base::Int), bottom())],
        vec![vec!["x".into()]],
    );
    let mut err_req = base_request()?;
    err_req.program.sources = vec![se];
    err_req.program.plans = vec![Plan(te.clone(), Op::Read(0, Arm::Ok))];
    err_req.context.grants = vec![Grant::AllowRead(
        Target::Db("db".into(), "t".into()),
        Vec::new(),
    )];
    let x_f = te.fields[0].clone();
    let div = ann(
        Expr {
            ty: ScalarTy::required(Base::Int),
            label: bottom(),
            failure: bottom(),
            grain: ColGrain {
                risk: Risk::Current,
                origins: Vec::new(),
            },
            term: Term::Bin(
                Binary::Div,
                Box::new(fld(&x_f)),
                Box::new(Expr {
                    ty: ScalarTy::required(Base::Int),
                    label: bottom(),
                    failure: bottom(),
                    grain: ColGrain {
                        risk: Risk::Current,
                        origins: Vec::new(),
                    },
                    term: Term::Lit(Value(ScalarTy::required(Base::Int), Payload::Int(0))),
                }),
            ),
        },
        &te.fields,
    );
    let d_idx = append_plan(
        &mut err_req.program,
        Some(&err_req.context),
        Op::Derive(0, vec![("y".into(), div)]),
    )
    .map_err(|c| format!("append_plan failed: {c:?}"))?;
    let td = err_req.program.plans[d_idx].0.clone();
    err_req.program.sinks = vec![Sink {
        name: "out".into(),
        plan: d_idx,
        ty: SinkTy(Destination::Stdout, td, Vec::new()),
    }];
    err_req.live.inputs = vec![Input::RowsInput(
        0,
        vec![Record::Row(vec![Value(
            ScalarTy::required(Base::Int),
            Payload::Int(5),
        )])],
    )];
    check_observer_parity(&err_req, "observe", None, true, &["(failure arithmetic)"])?;
    Ok(())
}

#[test]
fn observer_parity_released_redaction_sorting_and_clearances() -> TestResult {
    let dual_lbl = Label {
        tags: vec!["ferpa".into(), "pii".into()],
        trust: Trust::Trusted,
    };
    let pii_lbl = Label {
        tags: vec!["pii".into()],
        trust: Trust::Trusted,
    };
    let (mut s0, mut t0) = db_source(
        "s",
        "t",
        0,
        vec![
            ("id", ScalarTy::required(Base::Int), bottom()),
            ("pub_v", ScalarTy::required(Base::Int), dual_lbl.clone()),
            ("dual", ScalarTy::required(Base::Text), dual_lbl),
            ("tag_pii", ScalarTy::required(Base::Int), pii_lbl),
        ],
        vec![vec!["id".into()]],
    );
    t0.outcome = t0.all();
    s0.ty.1 = t0.clone();

    let mut req = base_request()?;
    req.program.sources = vec![s0];
    req.program.plans = vec![Plan(t0.clone(), Op::Read(0, Arm::Ok))];
    req.context.grants = vec![
        Grant::AllowRead(
            Target::Db("db".into(), "t".into()),
            vec!["ferpa".into(), "pii".into()],
        ),
        Grant::AllowWrite(
            Target::File("released.parquet".into()),
            vec!["ferpa".into(), "pii".into()],
        ),
        Grant::AllowExport(
            Target::File("released.parquet".into()),
            vec!["ferpa".into(), "pii".into()],
        ),
        Grant::AllowWrite(
            Target::File("raw.parquet".into()),
            vec!["ferpa".into(), "pii".into()],
        ),
        Grant::AllowExport(
            Target::File("raw.parquet".into()),
            vec!["ferpa".into(), "pii".into()],
        ),
    ];
    req.context.approvals.push((
        1,
        "approved release".into(),
        vec!["ferpa".into(), "pii".into()],
    ));
    let decl_idx = append_plan(
        &mut req.program,
        Some(&req.context),
        Op::Declassify(0, "pub_v".into(), "approved release".into()),
    )
    .map_err(|c| format!("append_plan failed: {c:?}"))?;
    let t_decl = req.program.plans[decl_idx].0.clone();
    req.program.sinks = vec![
        Sink {
            name: "released".into(),
            plan: decl_idx,
            ty: SinkTy(
                Destination::File("released.parquet".into(), true, false),
                t_decl,
                vec!["ferpa".into(), "pii".into()],
            ),
        },
        Sink {
            name: "raw".into(),
            plan: 0,
            ty: SinkTy(
                Destination::File("raw.parquet".into(), true, false),
                t0,
                vec!["ferpa".into(), "pii".into()],
            ),
        },
    ];
    req.live.inputs = vec![Input::RowsInput(
        0,
        vec![Record::Row(vec![
            Value(ScalarTy::required(Base::Int), Payload::Int(1)),
            Value(ScalarTy::required(Base::Int), Payload::Int(7)),
            Value(
                ScalarTy::required(Base::Text),
                Payload::Text("secret".into()),
            ),
            Value(ScalarTy::required(Base::Int), Payload::Int(42)),
        ])],
    )];

    check_observer_parity(&req, "observe", None, false, &["(withheld)"])?;
    check_observer_parity(&req, "observe-released", None, false, &["(withheld)"])?;

    req.context.export_enabled = true;
    check_observer_parity(&req, "observe", None, true, &["(withheld)"])?;
    check_observer_parity(
        &req,
        "observe-released",
        None,
        true,
        &[
            "(success ((0 (",
            "((int false) 7)",
            "[REDACTED:ferpa,pii]",
            "[REDACTED:pii]",
        ],
    )?;
    check_observer_parity(
        &req,
        "observe-released",
        Some("pii"),
        true,
        &[
            "(success ((0 (",
            "((int false) 7)",
            "[REDACTED:ferpa,pii]",
            "((int false) 42)",
        ],
    )?;
    check_observer_parity(
        &req,
        "observe",
        Some("pii,ferpa"),
        true,
        &["(success ((0 (", "(1 (", "((text false) \\\"secret\\\")"],
    )?;
    Ok(())
}
