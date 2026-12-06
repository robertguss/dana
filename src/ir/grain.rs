#![forbid(unsafe_code)]
use super::*;
impl Grain {
    pub fn covers(&self, names: &[String]) -> bool {
        self.1 || self.0.iter().any(|k| k.iter().all(|n| names.contains(n)))
    }
    pub fn normalize(&mut self) {
        if self.1 || self.0.iter().any(Vec::is_empty) {
            self.1 = true;
            self.0 = vec![vec![]];
            return;
        }
        for k in &mut self.0 {
            k.sort();
            k.dedup()
        }
        self.0.sort_by_cached_key(Wire::render);
        self.0.dedup();
        let keys = self.0.clone();
        self.0.retain(|k| {
            !keys
                .iter()
                .any(|j| j.len() < k.len() && j.iter().all(|n| k.contains(n)))
        })
    }
}
impl ColGrain {
    pub fn fan(&mut self) {
        self.0 = self.0.max(Risk::FannedOut)
    }
    pub fn merge(&mut self, b: &Self) {
        self.0 = self.0.max(b.0);
        self.1.extend_from_slice(&b.1);
        self.1.sort_by_cached_key(Wire::render);
        self.1.dedup()
    }
}
pub fn retain(t: &mut TableTy, names: &[String]) {
    t.3.0.retain(|k| k.iter().all(|n| names.contains(n)));
    for f in &mut t.0 {
        for o in &mut f.3.1 {
            if !o.1.iter().all(|n| names.contains(n)) {
                o.1.clear()
            }
        }
        f.3.1.sort_by_cached_key(Wire::render);
        f.3.1.dedup()
    }
}

pub fn recoverable(p: &Program, mut i: usize, name: &str, names: &[String]) -> bool {
    let mut n = name.to_owned();
    let mut key = names.to_vec();
    let mut domain = None;
    for _ in 0..p.2.len() {
        let Some(q) = p.2.get(i) else { return false };
        let Ok(f) = q.0.field(&n) else { return false };
        let Some(first) = f.3.1.first() else {
            return false;
        };
        let origin = *domain.get_or_insert(first.0);
        let same = |k: &[String]| k.len() == key.len() && key.iter().all(|x| k.contains(x));
        if key.is_empty()
            || key.iter().any(|x| q.0.field(x).is_err())
            || !f.3.1.iter().all(|o| o.0 == origin)
            || !f.3.1.iter().any(|o| same(&o.1))
        {
            return false;
        }
        i = match &q.1 {
            Op::Read(j, Arm::Ok) => {
                return i == origin && p.1.get(*j).is_some_and(|s| s.3.iter().any(|k| same(k)));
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
                if p.2.get(*a).is_some_and(|q| q.0.field(&n).is_ok()) {
                    *a
                } else {
                    *b
                }
            }
            Op::Derive(j, xs) => {
                for (k, e) in xs {
                    if key.contains(k) && !matches!(&e.4,Term::Field(old) if old == k) {
                        return false;
                    }
                }
                if let Some((_, e)) = xs.iter().find(|a| a.0 == n) {
                    let Term::Field(old) = &e.4 else { return false };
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
