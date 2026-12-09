#![forbid(unsafe_code)]
use crate::ir::{
    Bag, Environment, Fake, Input, MacEntry, Op, Permutation, Program, Record, Value, fixtures,
    quote, sha256::hmac_sha256,
};
use crate::oracle::{admission::admit, fixtures::table, plan};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn build_test_envs(p: &Program) -> Vec<Environment> {
    let mut envs = Vec::with_capacity(p.tests.len());
    for test in &p.tests {
        let needed = fixtures::reachable(p, test);
        let secret_map = test
            .1
            .iter()
            .filter_map(|f| match f {
                Fake::Secret(key, value) => Some((key.as_str(), value.as_str())),
                _ => None,
            })
            .collect::<BTreeMap<_, _>>();
        let mut inputs = Vec::new();
        let mut admitted_inputs = vec![[Vec::new(), Vec::new()]; p.sources.len()];
        let mut runtime_ok = true;
        for (index, source) in p.sources.iter().enumerate() {
            let Some(rows) = test.1.iter().find_map(|f| match f {
                Fake::Rows(i, rows) if *i == index => Some(rows),
                _ => None,
            }) else {
                continue;
            };
            let rows = table(rows, &source.ty.1)
                .map(|rows| rows.into_iter().map(Record::Row).collect::<Vec<_>>());
            let records = match rows {
                Ok(records) => {
                    match admit(source, records.iter().cloned()) {
                        Ok(rows) => admitted_inputs[index] = rows,
                        Err(_) => runtime_ok = false,
                    }
                    records
                }
                Err(_) => {
                    runtime_ok = false;
                    vec![]
                }
            };
            inputs.push(Input::RowsInput(index, records));
        }

        let mut perms: Vec<Permutation> = Vec::new();
        let mut macs: Vec<MacEntry> = Vec::new();
        if runtime_ok {
            let needs_aux = needed
                .iter()
                .any(|&i| matches!(p.plans[i].1, Op::Shuffle(_) | Op::Pseudonymize(..)));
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
        envs.push(Environment {
            inputs,
            permutations: perms,
            macs,
        });
    }
    envs
}

fn precompute_aux(
    p: &Program,
    needed: &BTreeSet<usize>,
    inputs: &[[Vec<Vec<Value>>; 2]],
    secrets: &BTreeMap<&str, &str>,
    perms: &mut Vec<Permutation>,
    macs: &mut Vec<MacEntry>,
) {
    let mut bags: Vec<Bag> = Vec::with_capacity(p.plans.len());
    for (i, q) in p.plans.iter().enumerate() {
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
                let Some(col_idx) = p.plans[*j]
                    .0
                    .fields
                    .iter()
                    .position(|f| f.name == *field_name)
                else {
                    return;
                };
                let Some(secret_val) = secrets.get(key_name.as_str()) else {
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
