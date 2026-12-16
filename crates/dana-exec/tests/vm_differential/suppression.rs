#![forbid(unsafe_code)]

use crate::assert_three_way_ok;
use dana_core::frontend::check_source;
use dana_core::host::{lock::parse_lock, policy::parse_policy};
use dana_core::ir::{Environment, Input, Payload, Record, ScalarTy, Value};
use dana_core::oracle;
use std::error::Error;
use std::path::Path;

fn field_ty(t: &dana_core::ir::TableTy, i: usize) -> ScalarTy {
    t.fields[i].ty
}

#[test]
fn slice2a_suppression_reconstruction_closure_three_way_parity() -> Result<(), Box<dyn Error>> {
    let lean_bin = crate::repo::repo_root().join("formal/.lake/build/bin/danacore");
    let lock = parse_lock(
        b"file \"g.csv\" {\n\
            row []\n\
            order []\n\
            pid: bigint [person_id]\n\
            grp: text [trusted]\n\
            val: bigint []\n\
          }\n",
    )
    .map_err(|e| e.to_string())?;
    let pol = parse_policy(b"allow read file \"g.csv\" []\n").map_err(|e| e.to_string())?;
    let src = br#"
schema Rec {
  pid: Int
  grp: Text
  val: Int
}
source s = file("g.csv") as Rec
pipeline dropped = s.ok
  |> group_by(.grp)
  |> summarize(n: count(), tot: sum(.val))
  |> suppress_small_groups(min: 5, distinct_by: .pid, mode: drop)
pipeline masked = s.ok
  |> group_by(.grp)
  |> summarize(n: count(), tot: sum(.val))
  |> suppress_small_groups(min: 5, distinct_by: .pid, mode: mask)
pipeline cells = s.ok
  |> group_by(.grp)
  |> summarize(n: count(), tot: sum(.val))
  |> suppress_small_cells(min: 5, distinct_by: .pid, columns: [.tot])
sink s_drop = stdout from dropped
sink s_mask = stdout from masked
sink s_cells = stdout from cells
"#;
    let unit = check_source(src, &pol, Some(&lock))
        .map_err(|d| d.render(std::str::from_utf8(src).ok()))?;
    let tx = &unit.program.sources[0].ty.1;
    let make_row = |pid: i64, grp: &str, val: i64| {
        Record::Row(vec![
            Value(field_ty(tx, 0), Payload::Int(pid)),
            Value(field_ty(tx, 1), Payload::Text(grp.into())),
            Value(field_ty(tx, 2), Payload::Int(val)),
        ])
    };

    struct Case<'a> {
        label: &'a str,
        groups: &'a [(&'a str, usize)],
        expected_surviving: usize,
    }
    let cases = [
        Case {
            label: "one_plus_one_equals_two",
            groups: &[("A", 1), ("B", 1), ("C", 5), ("D", 8)],
            expected_surviving: 1,
        },
        Case {
            label: "one_plus_four_equals_five",
            groups: &[("A", 1), ("B", 4), ("C", 5), ("D", 8)],
            expected_surviving: 1,
        },
        Case {
            label: "five_ones_equals_five",
            groups: &[
                ("A", 1),
                ("B", 1),
                ("C", 1),
                ("D", 1),
                ("E", 1),
                ("F", 5),
                ("G", 8),
            ],
            expected_surviving: 1,
        },
    ];

    for case in &cases {
        let label = case.label;
        let expected_surviving_drop_rows = case.expected_surviving;
        let mut rows = Vec::new();
        let mut pid = 1i64;
        for &(grp, cnt) in case.groups {
            for _ in 0..cnt {
                rows.push(make_row(pid, grp, 10));
                pid += 1;
            }
        }
        let env = Environment {
            inputs: vec![Input::RowsInput(0, rows)],
            permutations: vec![],
            macs: vec![],
        };
        let req = unit.to_request(env, false);
        assert_three_way_ok(Path::new(&lean_bin), &req)?;
        let res = oracle::eval(req);
        let dana_core::ir::Result::Ok(_, intents, _) = res else {
            return Err(format!("case '{label}' unexpectedly failed").into());
        };
        assert_eq!(
            intents[0].1.len(),
            expected_surviving_drop_rows,
            "case '{label}' drop survivors mismatch"
        );
        let masked_visible = intents[1]
            .1
            .iter()
            .filter(|r| r[1].1 != Payload::None)
            .count();
        assert_eq!(
            masked_visible, expected_surviving_drop_rows,
            "case '{label}' mask visible rows mismatch"
        );
        let cell_visible = intents[2]
            .1
            .iter()
            .filter(|r| r[2].1 != Payload::None)
            .count();
        assert_eq!(
            cell_visible, expected_surviving_drop_rows,
            "case '{label}' cell visible rows mismatch"
        );
    }
    Ok(())
}
