#![forbid(unsafe_code)]
use super::*;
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

pub fn recoverable(p: &Program, mut i: usize, name: &str, names: &[String]) -> bool {
    let mut n = name.to_owned();
    let mut key = names.to_vec();
    let mut domain = None;
    for _ in 0..p.plans.len() {
        let Some(q) = p.plans.get(i) else {
            return false;
        };
        let Ok(f) = q.0.field(&n) else { return false };
        let Some(first) = f.grain.origins.first() else {
            return false;
        };
        let origin = *domain.get_or_insert(first.plan);
        let same = |k: &[String]| k.len() == key.len() && key.iter().all(|x| k.contains(x));
        if key.is_empty()
            || key.iter().any(|x| q.0.field(x).is_err())
            || !f.grain.origins.iter().all(|o| o.plan == origin)
            || !f.grain.origins.iter().any(|o| same(&o.determinant))
        {
            return false;
        }
        i = match &q.1 {
            Op::Read(j, Arm::Ok) => {
                return i == origin
                    && p.sources
                        .get(*j)
                        .is_some_and(|s| s.keys.iter().any(|k| same(k)));
            }
            Op::Rename(j, pairs) => {
                for x in std::iter::once(&mut n).chain(&mut key) {
                    if let Some((_, old)) = pairs.iter().find(|pair| pair.0 == *x) {
                        x.clone_from(old);
                    }
                }
                *j
            }
            Op::Join(kind, a, b, ns) => {
                if ns.contains(&n) && !matches!(kind, Kind::Semi | Kind::Anti) {
                    return false;
                }
                if p.plans.get(*a).is_some_and(|q| q.0.field(&n).is_ok()) {
                    *a
                } else {
                    *b
                }
            }
            Op::Derive(j, xs) => {
                for (k, e) in xs {
                    if key.contains(k) && !matches!(&e.term,Term::Field(old) if old == k) {
                        return false;
                    }
                }
                if let Some((_, e)) = xs.iter().find(|a| a.0 == n) {
                    let Term::Field(old) = &e.term else {
                        return false;
                    };
                    n = old.clone();
                }
                *j
            }
            Op::Redact(j, ns) if !ns.contains(&n) && !key.iter().any(|x| ns.contains(x)) => *j,
            Op::Pseudonymize(j, m, ..) if !key.contains(m) => *j,
            Op::Longer(j, cols, name, value)
                if n != *name && n != *value && !key.iter().any(|x| cols.contains(x)) =>
            {
                *j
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
            | Op::Declassify(j, ..) => *j,
            _ => return false,
        };
    }
    false
}
