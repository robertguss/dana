#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};

static ACTIVE_SCOPES: AtomicUsize = AtomicUsize::new(0);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FaultKind {
    StageCreate = 0,
    CommitRename = 1,
    LedgerAppendWrite = 2,
    LedgerAppendSync = 3,
    LedgerPartialWrite = 4,
    MemoryReserve = 5,
}

impl FaultKind {
    pub const COUNT: usize = 6;

    const _INVARIANT: () = {
        assert!(Self::COUNT == 6);
        assert!(Self::MemoryReserve as usize + 1 == Self::COUNT);
    };

    #[must_use]
    pub const fn as_index(self) -> usize {
        self as usize
    }

    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::StageCreate => "stage_create",
            Self::CommitRename => "commit_rename",
            Self::LedgerAppendWrite => "ledger_append_write",
            Self::LedgerAppendSync => "ledger_append_sync",
            Self::LedgerPartialWrite => "ledger_partial_write",
            Self::MemoryReserve => "memory_reserve",
        }
    }

    #[must_use]
    pub const fn event_tag(self) -> &'static str {
        match self {
            Self::StageCreate => "fault_stage_create",
            Self::CommitRename => "fault_commit_rename",
            Self::LedgerAppendWrite => "fault_ledger_append_write",
            Self::LedgerAppendSync => "fault_ledger_append_sync",
            Self::LedgerPartialWrite => "fault_ledger_partial_write",
            Self::MemoryReserve => "fault_memory_reserve",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FaultDecision {
    Allow,
    Fail(String),
    PartialWrite(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FaultRule {
    pub kind: FaultKind,
    pub trigger_at: usize,
    pub partial_bytes: usize,
}

#[derive(Clone, Debug, Default)]
pub struct SimPlan {
    pub rules: Vec<FaultRule>,
}

impl SimPlan {
    #[must_use]
    pub fn observe_only() -> Self {
        Self { rules: Vec::new() }
    }

    #[must_use]
    pub fn fail_at(kind: FaultKind, trigger_at: usize) -> Self {
        Self {
            rules: vec![FaultRule {
                kind,
                trigger_at,
                partial_bytes: 0,
            }],
        }
    }

    #[must_use]
    pub fn partial_ledger_at(trigger_at: usize, partial_bytes: usize) -> Self {
        Self {
            rules: vec![FaultRule {
                kind: FaultKind::LedgerPartialWrite,
                trigger_at,
                partial_bytes: partial_bytes.max(1),
            }],
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct SimReport {
    pub kind_hits: [usize; FaultKind::COUNT],
    pub triggered: Vec<(FaultKind, usize)>,
    pub events: BTreeMap<&'static str, u64>,
}

impl SimReport {
    pub fn merge(&mut self, other: &Self) {
        for (dst, src) in self.kind_hits.iter_mut().zip(other.kind_hits) {
            *dst = dst.saturating_add(src);
        }
        self.triggered.extend(other.triggered.iter().copied());
        for (&k, &v) in &other.events {
            *self.events.entry(k).or_insert(0) =
                self.events.get(k).copied().unwrap_or(0).saturating_add(v);
        }
    }

    #[must_use]
    pub fn event_count(&self, tag: &str) -> u64 {
        self.events.get(tag).copied().unwrap_or(0)
    }
}

#[derive(Debug)]
struct SimState {
    plan: SimPlan,
    report: SimReport,
}

thread_local! {
    static ACTIVE_SIM: RefCell<Option<SimState>> = const { RefCell::new(None) };
}

pub struct SimScope {
    prev: Option<SimState>,
    finished: bool,
}

impl SimScope {
    #[must_use]
    pub fn install(plan: SimPlan) -> Self {
        ACTIVE_SCOPES.fetch_add(1, Ordering::AcqRel);
        let prev = ACTIVE_SIM.with(|slot| {
            slot.borrow_mut().replace(SimState {
                plan,
                report: SimReport::default(),
            })
        });
        Self {
            prev,
            finished: false,
        }
    }

    #[must_use]
    pub fn observe_only() -> Self {
        Self::install(SimPlan::observe_only())
    }

    #[must_use]
    pub fn finish(mut self) -> SimReport {
        self.finished = true;
        let prev = self.prev.take();
        let taken = ACTIVE_SIM.with(|slot| {
            let mut guard = slot.borrow_mut();
            let cur = guard.take();
            *guard = prev;
            cur
        });
        ACTIVE_SCOPES.fetch_sub(1, Ordering::AcqRel);
        taken.map_or_else(SimReport::default, |s| s.report)
    }
}

impl Drop for SimScope {
    fn drop(&mut self) {
        if !self.finished {
            self.finished = true;
            let prev = self.prev.take();
            ACTIVE_SIM.with(|slot| {
                *slot.borrow_mut() = prev;
            });
            ACTIVE_SCOPES.fetch_sub(1, Ordering::AcqRel);
        }
    }
}

#[inline]
#[must_use]
pub(crate) fn check_fault(kind: FaultKind) -> FaultDecision {
    if ACTIVE_SCOPES.load(Ordering::Relaxed) == 0 {
        return FaultDecision::Allow;
    }
    ACTIVE_SIM.with(|slot| {
        let mut guard = slot.borrow_mut();
        let Some(state) = guard.as_mut() else {
            return FaultDecision::Allow;
        };
        let idx = kind.as_index();
        let hit = state.report.kind_hits[idx];
        state.report.kind_hits[idx] = hit.saturating_add(1);
        for rule in &state.plan.rules {
            if rule.kind == kind && rule.trigger_at == hit {
                state.report.triggered.push((kind, hit));
                *state.report.events.entry(kind.event_tag()).or_insert(0) += 1;
                if kind == FaultKind::LedgerPartialWrite {
                    return FaultDecision::PartialWrite(rule.partial_bytes.max(1));
                }
                return FaultDecision::Fail(format!(
                    "injected {} fault at call {hit}",
                    kind.label()
                ));
            }
        }
        FaultDecision::Allow
    })
}

#[inline]
pub(crate) fn record_event(tag: &'static str) {
    if ACTIVE_SCOPES.load(Ordering::Relaxed) == 0 {
        return;
    }
    ACTIVE_SIM.with(|slot| {
        let mut guard = slot.borrow_mut();
        if let Some(state) = guard.as_mut() {
            *state.report.events.entry(tag).or_insert(0) += 1;
        }
    });
}
