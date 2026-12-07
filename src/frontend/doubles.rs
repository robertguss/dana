#![forbid(unsafe_code)]
use super::{Diagnostic, ast::Program as AstProgram};
use crate::{
    ir::{
        Bag, Environment, Fake, Input, MacEntry, Op, Permutation, Program, Record, Value, fixtures,
        quote, sha256::hmac_sha256,
    },
    oracle::{admission::admit, plan, scalar::eval_expr},
};
use std::collections::{BTreeMap, BTreeSet};

pub fn build_test_envs(ast: &AstProgram, p: &Program) -> Result<Vec<Environment>, Diagnostic> {
    let mut envs = Vec::with_capacity(p.4.len());
    for (t_idx, test) in p.4.iter().enumerate() {
        let test_span = ast
            .decls
            .iter()
            .filter_map(|d| match d {
                super::ast::Decl::Test(t) => Some(t.span),
                _ => None,
            })
            .nth(t_idx);
        let needed = fixtures::reachable(p, test);
        let mut secret_map = BTreeMap::new();
        for f in &test.1 {
            if let Fake::Secret(k, v) = f {
                secret_map.insert(k.clone(), v.clone());
            }
        }
        for &plan_idx in &needed {
            if let Op::Pseudonymize(_, _, key, _) = &p.2[plan_idx].1 {
                let Some(val) = secret_map.get(key) else {
                    return Err(Diagnostic::new(
                        "E0301",
                        test_span,
                        format!("missing fake_secret for pseudonymize key '{key}'"),
                    ));
                };
                if val.len() < 32 {
                    return Err(Diagnostic::new(
                        "E0301",
                        test_span,
                        format!(
                            "fake_secret for pseudonymize key '{key}' must be at least 32 bytes"
                        ),
                    ));
                }
            }
        }

        let mut inputs = Vec::new();
        let mut admitted_inputs: Vec<[Vec<Vec<Value>>; 2]> =
            vec![[Vec::new(), Vec::new()]; p.1.len()];
        let mut runtime_ok = true;

        for (s_idx, s) in p.1.iter().enumerate() {
            let Some(fake) = test
                .1
                .iter()
                .find(|f| matches!(f, Fake::Rows(j, _) if *j == s_idx))
            else {
                continue;
            };
            match fake {
                Fake::Rows(_, expr_rows) => {
                    let mut recs = Vec::with_capacity(expr_rows.len());
                    let mut eval_failed = false;
                    for r in expr_rows {
                        let mut vals = Vec::with_capacity(r.len());
                        for (e, f) in r.iter().zip(&s.1.1.0) {
                            match eval_expr(e, &[], &[]) {
                                Ok(val) => vals.push(Value(f.1, val.1)),
                                Err(_) => {
                                    eval_failed = true;
                                    break;
                                }
                            }
                        }
                        if eval_failed {
                            break;
                        }
                        recs.push(Record::Row(vals));
                    }
                    if eval_failed {
                        runtime_ok = false;
                        inputs.push(Input::RowsInput(s_idx, Vec::new()));
                    } else {
                        if let Ok(adm) = admit(s, recs.clone().into_iter()) {
                            admitted_inputs[s_idx] = adm;
                        } else {
                            runtime_ok = false;
                        }
                        inputs.push(Input::RowsInput(s_idx, recs));
                    }
                }
                Fake::Secret(..) => (),
            }
        }

        let mut perms: Vec<Permutation> = Vec::new();
        let mut macs: Vec<MacEntry> = Vec::new();
        if runtime_ok {
            let needs_aux = needed
                .iter()
                .any(|&i| matches!(p.2[i].1, Op::Shuffle(_) | Op::Pseudonymize(..)));
            if needs_aux {
                precompute_aux(
                    p,
                    &needed,
                    &admitted_inputs,
                    &secret_map,
                    &mut perms,
                    &mut macs,
                );
            }
        }
        perms.sort_by_cached_key(crate::ir::Wire::render);
        macs.sort_by_cached_key(crate::ir::Wire::render);
        envs.push(Environment(inputs, perms, macs));
    }
    Ok(envs)
}

fn precompute_aux(
    p: &Program,
    needed: &BTreeSet<usize>,
    inputs: &[[Vec<Vec<Value>>; 2]],
    secrets: &BTreeMap<String, String>,
    perms: &mut Vec<Permutation>,
    macs: &mut Vec<MacEntry>,
) {
    let mut bags: Vec<Bag> = Vec::with_capacity(p.2.len());
    for (i, q) in p.2.iter().enumerate() {
        if !needed.contains(&i) {
            bags.push((i, Vec::new()));
            continue;
        }
        match &q.1 {
            Op::Shuffle(j) => {
                let len = bags[*j].1.len();
                if !perms.iter().any(|x| x.0 == i && x.1 == len) {
                    perms.push((i, len, (0..len).collect()));
                }
                bags.push((i, bags[*j].1.clone()));
            }
            Op::Pseudonymize(j, field_name, key_name, version) => {
                let Some(col_idx) = p.2[*j].0.0.iter().position(|f| f.0 == *field_name) else {
                    return;
                };
                let Some(secret_val) = secrets.get(key_name) else {
                    return;
                };
                for r in &bags[*j].1 {
                    let v = &r[col_idx];
                    let exists = macs.iter().any(|m| {
                        m.0 == *key_name && m.1 == *version && m.2 == *field_name && m.3 == *v
                    });
                    if !exists {
                        let preimage = format!(
                            "(pseudonym {} {} {})\n",
                            version,
                            quote(field_name),
                            crate::ir::Wire::render(v)
                        );
                        let digest = hmac_sha256(secret_val.as_bytes(), preimage.as_bytes());
                        macs.push(MacEntry(
                            key_name.clone(),
                            *version,
                            field_name.clone(),
                            v.clone(),
                            digest,
                        ));
                    }
                }
                match plan::evaluate(p, i, inputs, &bags, perms, macs) {
                    Ok(rows) => bags.push((i, rows)),
                    Err(_) => return,
                }
            }
            _ => match plan::evaluate(p, i, inputs, &bags, perms, macs) {
                Ok(rows) => bags.push((i, rows)),
                Err(_) => return,
            },
        }
    }
}
