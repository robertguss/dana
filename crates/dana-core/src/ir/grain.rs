#![forbid(unsafe_code)]
use super::*;
use std::collections::BTreeMap;

impl Grain {
    pub fn covers(&self, names: &[String]) -> bool {
        self.singleton
            || self
                .keys
                .iter()
                .any(|k| k.iter().all(|n| names.contains(n)))
    }
    pub fn normalize(&mut self) {
        if self.singleton || self.keys.iter().any(Vec::is_empty) {
            self.singleton = true;
            self.keys = vec![vec![]];
            return;
        }
        for k in &mut self.keys {
            k.sort();
            k.dedup()
        }
        self.keys.sort_by_cached_key(Wire::render);
        self.keys.dedup();
        let keys = self.keys.clone();
        self.keys.retain(|k| {
            !keys
                .iter()
                .any(|j| j.len() < k.len() && j.iter().all(|n| k.contains(n)))
        })
    }
}
impl ColGrain {
    pub fn fan(&mut self) {
        self.risk = self.risk.max(Risk::FannedOut)
    }
    pub fn merge(&mut self, b: &Self) {
        self.risk = self.risk.max(b.risk);
        self.origins.extend_from_slice(&b.origins);
        self.origins.sort_by_cached_key(Wire::render);
        self.origins.dedup()
    }
}

pub fn coherent_origins(origins: &[Origin]) -> bool {
    !origins.iter().any(|o1| {
        origins
            .iter()
            .any(|o2| o1.plan == o2.plan && o1.stream != o2.stream)
    })
}

pub fn disjoint_plans(a: &[Origin], b: &[Origin]) -> bool {
    !a.iter().any(|o| b.iter().any(|p| o.plan == p.plan))
}

pub fn read_ancestors(p: &Program, limit: usize, start: usize) -> Vec<usize> {
    let prefix = &p.plans[..limit.min(p.plans.len())];
    let mut needed = if start < prefix.len() {
        vec![start]
    } else {
        vec![]
    };
    let mut reads = vec![];
    for (idx, q) in prefix.iter().enumerate().rev() {
        if needed.contains(&idx) {
            if matches!(q.1, Op::Read(..)) {
                reads.push(idx);
            } else {
                needed.extend(q.1.parents());
            }
        }
    }
    reads.sort_unstable();
    reads.dedup();
    reads
}

pub fn table_origins(t: &TableTy, reads: &[usize], fresh_plan: usize) -> Vec<Origin> {
    let mut origins = vec![Origin {
        plan: fresh_plan,
        stream: 0,
        determinant: vec![],
    }];
    let mut seen_plans = vec![];
    for f in &t.fields {
        for o in &f.grain.origins {
            seen_plans.push(o.plan);
            origins.push(Origin {
                plan: o.plan,
                stream: o.stream,
                determinant: vec![],
            });
        }
    }
    for &r in reads {
        if !seen_plans.contains(&r) {
            origins.push(Origin {
                plan: r,
                stream: 0,
                determinant: vec![],
            });
        }
    }
    origins.sort_by_cached_key(Wire::render);
    origins.dedup();
    origins
}

pub fn next_stream(t: &TableTy) -> usize {
    t.fields
        .iter()
        .flat_map(|f| &f.grain.origins)
        .map(|o| o.stream + 1)
        .max()
        .unwrap_or(0)
}

pub fn shift_origins(g: &ColGrain, shift: usize) -> ColGrain {
    let mut origins: Vec<Origin> = g
        .origins
        .iter()
        .map(|o| Origin {
            plan: o.plan,
            stream: o.stream + shift,
            determinant: o.determinant.clone(),
        })
        .collect();
    origins.sort_by_cached_key(Wire::render);
    origins.dedup();
    ColGrain {
        risk: g.risk,
        origins,
    }
}

pub fn canonicalize_streams(fields: &mut [Field]) {
    let mut streams: Vec<usize> = fields
        .iter()
        .flat_map(|f| &f.grain.origins)
        .map(|o| o.stream)
        .collect();
    streams.sort_unstable();
    streams.dedup();
    for f in fields {
        for o in &mut f.grain.origins {
            if let Ok(pos) = streams.binary_search(&o.stream) {
                o.stream = pos;
            }
        }
        f.grain.origins.sort_by_cached_key(Wire::render);
        f.grain.origins.dedup();
    }
}

pub fn retain(t: &mut TableTy, names: &[String]) {
    t.grain.keys.retain(|k| k.iter().all(|n| names.contains(n)));
    for f in &mut t.fields {
        for o in &mut f.grain.origins {
            if !o.determinant.iter().all(|n| names.contains(n)) {
                o.determinant.clear()
            }
        }
        f.grain.origins.sort_by_cached_key(Wire::render);
        f.grain.origins.dedup()
    }
}

fn same_key(key: &[String], k: &[String]) -> bool {
    k.len() == key.len() && key.iter().all(|x| k.contains(x))
}

type PathMemo = BTreeMap<(usize, String, Key), Option<(usize, Key)>>;

fn certified_path(
    p: &Program,
    domain: usize,
    fuel: usize,
    i: usize,
    name: &str,
    key: &[String],
    memo: &mut PathMemo,
) -> Option<(usize, Key)> {
    if fuel == 0 {
        return None;
    }
    let memo_key = (i, name.to_owned(), key.to_vec());
    if let Some(cached) = memo.get(&memo_key) {
        return cached.clone();
    }
    let res = (|| {
        let q = p.plans.get(i)?;
        let f = q.0.field(name).ok()?;
        if key.is_empty()
            || key.iter().any(|x| q.0.field(x).is_err())
            || !f.grain.origins.iter().all(|o| o.plan == domain)
            || !f
                .grain
                .origins
                .iter()
                .any(|o| same_key(key, &o.determinant))
        {
            return None;
        }
        match &q.1 {
            Op::Read(j, Arm::Ok) => {
                let intro = p.plans.iter().position(|x| x.1 == Op::Read(*j, Arm::Ok));
                (intro == Some(domain)
                    && p.sources
                        .get(*j)
                        .is_some_and(|s| s.keys.iter().any(|k| same_key(key, k))))
                .then(|| (domain, key.to_vec()))
            }
            Op::Union(a, b) => {
                if *a >= i || *b >= i {
                    return None;
                }
                let left = certified_path(p, domain, fuel - 1, *a, name, key, memo)?;
                let right = certified_path(p, domain, fuel - 1, *b, name, key, memo)?;
                (left == right).then_some(left)
            }
            Op::Rename(j, pairs) => {
                if *j >= i {
                    return None;
                }
                let map_old = |x: &str| {
                    pairs
                        .iter()
                        .find(|pair| pair.0 == x)
                        .map_or_else(|| x.to_owned(), |(_, old)| old.clone())
                };
                let next_name = map_old(name);
                let next_key: Vec<String> = key.iter().map(|x| map_old(x)).collect();
                certified_path(p, domain, fuel - 1, *j, &next_name, &next_key, memo)
            }
            Op::Join(kind, a, b, ns) => {
                if ns.iter().any(|x| x == name) && !matches!(kind, Kind::Semi | Kind::Anti) {
                    return None;
                }
                let parent = if p.plans.get(*a).is_some_and(|q| q.0.field(name).is_ok()) {
                    *a
                } else {
                    *b
                };
                if parent >= i {
                    return None;
                }
                certified_path(p, domain, fuel - 1, parent, name, key, memo)
            }
            Op::Derive(j, xs) => {
                if *j >= i {
                    return None;
                }
                for (k, e) in xs {
                    if key.contains(k) && !matches!(&e.term, Term::Field(old) if old == k) {
                        return None;
                    }
                }
                let next_name = if let Some((_, e)) = xs.iter().find(|a| a.0 == name) {
                    let Term::Field(old) = &e.term else {
                        return None;
                    };
                    old.as_str()
                } else {
                    name
                };
                certified_path(p, domain, fuel - 1, *j, next_name, key, memo)
            }
            Op::Redact(j, ns)
                if *j < i
                    && !ns.iter().any(|x| x == name)
                    && !key.iter().any(|x| ns.contains(x)) =>
            {
                certified_path(p, domain, fuel - 1, *j, name, key, memo)
            }
            Op::Pseudonymize(j, m, ..) if *j < i && !key.contains(m) => {
                certified_path(p, domain, fuel - 1, *j, name, key, memo)
            }
            Op::Longer(j, cols, lname, value)
                if *j < i
                    && name != lname
                    && name != value
                    && !key.iter().any(|x| cols.contains(x)) =>
            {
                certified_path(p, domain, fuel - 1, *j, name, key, memo)
            }
            Op::Where(j, _)
            | Op::Select(j, _)
            | Op::Drop(j, _)
            | Op::Sort(j, _)
            | Op::Limit(j, _)
            | Op::Distinct(j)
            | Op::Dedupe(j, _)
            | Op::Shuffle(j)
            | Op::Window(j, ..)
            | Op::Declassify(j, ..)
                if *j < i =>
            {
                certified_path(p, domain, fuel - 1, *j, name, key, memo)
            }
            _ => None,
        }
    })();
    memo.insert(memo_key, res.clone());
    res
}

pub fn recoverable(p: &Program, i: usize, name: &str, names: &[String]) -> bool {
    let Some(first) = p
        .plans
        .get(i)
        .and_then(|q| q.0.field(name).ok())
        .and_then(|f| f.grain.origins.first())
    else {
        return false;
    };
    let mut memo = PathMemo::new();
    certified_path(p, first.plan, p.plans.len(), i, name, names, &mut memo).is_some()
}
