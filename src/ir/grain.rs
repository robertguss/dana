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

pub fn recoverable(p: &Program, i: usize, n: &str, key: &[String]) -> bool {
    let q = &p.2[i];
    let Ok(f) = q.0.field(n) else { return false };
    let Some(first) = f.3.1.first() else {
        return false;
    };
    if !f.3.1.iter().all(|o| o.0 == first.0)
        || !f
            .3
            .1
            .iter()
            .any(|o| o.1.len() == key.len() && key.iter().all(|k| o.1.contains(k)))
    {
        return false;
    }
    match &q.1 {
        Op::Read(j, Arm::Ok) => p.1[*j]
            .3
            .iter()
            .any(|k| k.len() == key.len() && key.iter().all(|n| k.contains(n))),
        Op::Rename(j, pairs) => {
            let old = |x: &str| {
                pairs
                    .iter()
                    .find(|a| a.0 == x)
                    .map_or_else(|| x.to_owned(), |a| a.1.clone())
            };
            recoverable(
                p,
                *j,
                &old(n),
                &key.iter().map(|x| old(x)).collect::<Vec<_>>(),
            )
        }
        Op::Join(kind, a, b, ns) => {
            if ns.iter().any(|x| x == n) && !matches!(kind, Kind::Semi | Kind::Anti) {
                return false;
            }
            recoverable(p, if p.2[*a].0.field(n).is_ok() { *a } else { *b }, n, key)
        }
        Op::Derive(j, xs) => match xs.iter().find(|a| a.0 == n) {
            Some((_, Expr(_, _, _, _, Term::Field(old)))) => recoverable(p, *j, old, key),
            None => recoverable(p, *j, n, key),
            _ => false,
        },
        Op::Where(j, _)
        | Op::Select(j, _)
        | Op::Drop(j, _)
        | Op::Sort(j, _)
        | Op::Limit(j, _)
        | Op::Distinct(j)
        | Op::Dedupe(j, _)
        | Op::Shuffle(j)
        | Op::Redact(j, _)
        | Op::Window(j, ..)
        | Op::Declassify(j, ..)
        | Op::Pseudonymize(j, ..)
        | Op::Longer(j, ..) => recoverable(p, *j, n, key),
        _ => false,
    }
}
