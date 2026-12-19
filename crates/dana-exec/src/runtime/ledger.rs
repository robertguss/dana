#![forbid(unsafe_code)]

use crate::formats::fs_safe::{FileIdentity, O_NOFOLLOW, file_identity, require_owner_only};
use crate::runtime::fault::{FaultDecision, FaultKind, check_fault};
use crate::runtime::ledger_codec::{parse_ledger_record, record_to_json};
use crate::runtime::versions::InputVersion;
use crate::secret::os_random_bytes;
use dana_core::host::has_no_controls;
use dana_core::host::policy::{BudgetTarget, Policy};
use dana_core::ir::fixtures::plan_ancestors;
use dana_core::ir::{Context, Destination, Program, Target, hex};
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

#[cfg(unix)]
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};

pub(crate) const LEDGER_VERSION: u64 = 1;
const MAX_LEDGER_BYTES: u64 = 128 * 1024 * 1024;
const MAX_IDEMPOTENCY_KEY_BYTES: usize = 128;

const _: () = {
    assert!(LEDGER_VERSION == 1);
    assert!(MAX_LEDGER_BYTES >= 1024 * 1024);
    assert!(MAX_IDEMPOTENCY_KEY_BYTES > 0);
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LedgerRelease {
    pub sink: String,
    pub plan: usize,
    pub reason: String,
    pub tags: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LedgerSinkSpec {
    pub index: usize,
    pub name: String,
    pub target: String,
    pub staged_sha256: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreparedRecord {
    pub run_id: String,
    pub ts_utc: String,
    pub idempotency_key: Option<String>,
    pub program_digest: String,
    pub policy_sha256: String,
    pub lock_sha256: Option<String>,
    pub input_versions: Vec<InputVersion>,
    pub releases: Vec<LedgerRelease>,
    pub budget_targets: Vec<String>,
    pub sinks: Vec<LedgerSinkSpec>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LedgerRecord {
    Prepared(PreparedRecord),
    SinkCommitted {
        run_id: String,
        ts_utc: String,
        sink_index: usize,
        sink_name: String,
        target: String,
    },
    Committed {
        run_id: String,
        ts_utc: String,
    },
    Failed {
        run_id: String,
        ts_utc: String,
        failed_sink: Option<String>,
        stage: String,
    },
}

#[derive(Clone, Debug)]
pub struct RunState {
    pub prepared: PreparedRecord,
    pub committed_sinks: BTreeSet<usize>,
    pub committed: bool,
    pub failed: bool,
    pub failed_sink: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub struct LedgerState {
    pub runs: BTreeMap<String, RunState>,
    pub run_order: Vec<String>,
    pub budget_usage: BTreeMap<String, usize>,
    pub idempotency_index: BTreeMap<String, String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IdempotencyOutcome {
    Proceed,
    AlreadyCommitted,
}

impl LedgerState {
    pub fn apply(&mut self, rec: LedgerRecord) -> Result<(), String> {
        match rec {
            LedgerRecord::Prepared(prep) => {
                if self.runs.contains_key(&prep.run_id) {
                    return Err(format!(
                        "corrupt ledger: duplicate prepared record for run '{}'",
                        prep.run_id
                    ));
                }
                if let Some(key) = &prep.idempotency_key
                    && self
                        .idempotency_index
                        .insert(key.clone(), prep.run_id.clone())
                        .is_some()
                {
                    return Err(format!("corrupt ledger: duplicate idempotency_key '{key}'"));
                }
                for bt in &prep.budget_targets {
                    *self.budget_usage.entry(bt.clone()).or_insert(0) += 1;
                }
                let id = prep.run_id.clone();
                self.run_order.push(id.clone());
                self.runs.insert(
                    id.clone(),
                    RunState {
                        prepared: prep,
                        committed_sinks: BTreeSet::new(),
                        committed: false,
                        failed: false,
                        failed_sink: None,
                    },
                );
                assert!(self.runs.contains_key(&id));
                assert_eq!(self.run_order.last().map(String::as_str), Some(id.as_str()));
                Ok(())
            }
            LedgerRecord::SinkCommitted {
                run_id, sink_index, ..
            } => {
                let run = self.runs.get_mut(&run_id).ok_or_else(|| {
                    format!("corrupt ledger: sink_committed for unknown run '{run_id}'")
                })?;
                if sink_index >= run.prepared.sinks.len() {
                    return Err(format!(
                        "corrupt ledger: sink_index {sink_index} out of range for run '{run_id}'"
                    ));
                }
                run.committed_sinks.insert(sink_index);
                Ok(())
            }
            LedgerRecord::Committed { run_id, .. } => {
                let run = self.runs.get_mut(&run_id).ok_or_else(|| {
                    format!("corrupt ledger: committed for unknown run '{run_id}'")
                })?;
                run.committed = true;
                run.failed = false;
                run.failed_sink = None;
                assert!(run.committed);
                assert!(!run.failed);
                Ok(())
            }
            LedgerRecord::Failed {
                run_id,
                failed_sink,
                ..
            } => {
                let run = self
                    .runs
                    .get_mut(&run_id)
                    .ok_or_else(|| format!("corrupt ledger: failed for unknown run '{run_id}'"))?;
                if !run.committed {
                    run.failed = true;
                    run.failed_sink = failed_sink;
                }
                Ok(())
            }
        }
    }

    pub fn check_release_budgets(
        &self,
        policy: &Policy,
        run_targets: &BTreeSet<BudgetTarget>,
    ) -> Result<(), String> {
        for target in run_targets {
            for (bt, max_runs) in policy.matching_release_budgets(target) {
                let key = bt.canonical_key();
                let used = match bt {
                    BudgetTarget::Target(Target::File(pat)) if pat.contains('*') => self
                        .budget_usage
                        .iter()
                        .filter_map(|(k, &cnt)| {
                            let rest = k.strip_prefix("file:")?;
                            let path = unquote_budget_file_key(rest)?;
                            dana_core::host::match_single_segment_pattern(pat, &path).then_some(cnt)
                        })
                        .sum(),
                    _ => self.budget_usage.get(&key).copied().unwrap_or(0),
                };
                if used >= max_runs {
                    return Err(format!(
                        "release budget exhausted for {key}: used {used} of {max_runs} allowed runs"
                    ));
                }
            }
        }
        Ok(())
    }

    pub fn check_idempotency_preflight(
        &self,
        key: &str,
        program_digest: &str,
        policy_sha256: &str,
        lock_sha256: Option<&str>,
    ) -> Result<bool, String> {
        let Some(run_id) = self.idempotency_index.get(key) else {
            return Ok(false);
        };
        let Some(run) = self.runs.get(run_id) else {
            return Err(format!("corrupt ledger: missing run '{run_id}'"));
        };
        if !run.committed {
            return Err(format!(
                "idempotency key '{key}' has incomplete run '{run_id}'; inspect with 'dana ledger status' and recover with --resume {run_id}"
            ));
        }
        if run.prepared.program_digest != program_digest
            || run.prepared.policy_sha256 != policy_sha256
            || run.prepared.lock_sha256.as_deref() != lock_sha256
        {
            return Err(format!(
                "idempotency key '{key}' already committed for run '{run_id}' with different program, policy, lock, or inputs"
            ));
        }
        Ok(true)
    }

    pub fn check_idempotency(
        &self,
        key: &str,
        program_digest: &str,
        policy_sha256: &str,
        lock_sha256: Option<&str>,
        input_versions: &[InputVersion],
    ) -> Result<IdempotencyOutcome, String> {
        let Some(run_id) = self.idempotency_index.get(key) else {
            return Ok(IdempotencyOutcome::Proceed);
        };
        let Some(run) = self.runs.get(run_id) else {
            return Err(format!("corrupt ledger: missing run '{run_id}'"));
        };
        let matched = run.prepared.program_digest == program_digest
            && run.prepared.policy_sha256 == policy_sha256
            && run.prepared.lock_sha256.as_deref() == lock_sha256
            && run.prepared.input_versions == input_versions;
        if run.committed {
            if matched {
                return Ok(IdempotencyOutcome::AlreadyCommitted);
            }
            return Err(format!(
                "idempotency key '{key}' already committed for run '{run_id}' with different program, policy, lock, or inputs"
            ));
        }
        Err(format!(
            "idempotency key '{key}' has incomplete run '{run_id}'; inspect with 'dana ledger status' and recover with --resume {run_id}"
        ))
    }

    pub fn check_resume_preflight(&self, run_id: &str) -> Result<BTreeSet<usize>, String> {
        let run = self
            .runs
            .get(run_id)
            .ok_or_else(|| format!("cannot resume unknown run_id '{run_id}'"))?;
        if run.committed {
            return Err(format!("run '{run_id}' is already committed"));
        }
        Ok(run.committed_sinks.clone())
    }

    pub fn verify_resume_match(
        &self,
        run_id: &str,
        program_digest: &str,
        policy_sha256: &str,
        lock_sha256: Option<&str>,
        input_versions: &[InputVersion],
        sinks: &[LedgerSinkSpec],
    ) -> Result<BTreeSet<usize>, String> {
        let run = self
            .runs
            .get(run_id)
            .ok_or_else(|| format!("cannot resume unknown run_id '{run_id}'"))?;
        if run.committed {
            return Err(format!("run '{run_id}' is already committed"));
        }
        if run.prepared.program_digest != program_digest {
            return Err(format!(
                "cannot resume run '{run_id}': program digest drifted since prepared"
            ));
        }
        if run.prepared.policy_sha256 != policy_sha256 {
            return Err(format!(
                "cannot resume run '{run_id}': policy SHA-256 drifted since prepared"
            ));
        }
        if run.prepared.lock_sha256.as_deref() != lock_sha256 {
            return Err(format!(
                "cannot resume run '{run_id}': schema.lock SHA-256 drifted since prepared"
            ));
        }
        if run.prepared.input_versions != input_versions {
            return Err(format!(
                "cannot resume run '{run_id}': input versions drifted since prepared"
            ));
        }
        if run.prepared.sinks.len() != sinks.len()
            || run
                .prepared
                .sinks
                .iter()
                .zip(sinks)
                .any(|(a, b)| a.index != b.index || a.name != b.name || a.target != b.target)
        {
            return Err(format!(
                "cannot resume run '{run_id}': sink definitions drifted since prepared"
            ));
        }
        Ok(run.committed_sinks.clone())
    }
}

pub struct LedgerSession {
    file: File,
    identity: FileIdentity,
    state: LedgerState,
}

impl LedgerSession {
    pub fn open_locked(path: &Path) -> Result<Self, String> {
        let (mut file, identity) = open_ledger_file(path, true)?;
        file.lock()
            .map_err(|e| format!("failed to acquire exclusive lock on ledger: {e}"))?;
        let state = read_ledger_state(&mut file)?;
        Ok(Self {
            file,
            identity,
            state,
        })
    }

    #[must_use]
    pub fn identity(&self) -> FileIdentity {
        self.identity
    }

    #[must_use]
    pub fn state(&self) -> &LedgerState {
        &self.state
    }

    pub fn append(&mut self, rec: LedgerRecord) -> Result<(), String> {
        let mut line = record_to_json(&rec).to_json_string();
        line.push('\n');
        self.file
            .seek(SeekFrom::End(0))
            .map_err(|e| format!("failed to seek ledger: {e}"))?;
        if let FaultDecision::Fail(msg) = check_fault(FaultKind::LedgerAppendWrite) {
            return Err(msg);
        }
        if let FaultDecision::PartialWrite(n) = check_fault(FaultKind::LedgerPartialWrite) {
            let cut = n.min(line.len().saturating_sub(1)).max(1);
            let _ = self.file.write_all(&line.as_bytes()[..cut]);
            let _ = self.file.flush();
            return Err(format!("injected partial ledger write ({cut} bytes)"));
        }
        self.file
            .write_all(line.as_bytes())
            .map_err(|e| format!("failed to write ledger record: {e}"))?;
        if let FaultDecision::Fail(msg) = check_fault(FaultKind::LedgerAppendSync) {
            return Err(msg);
        }
        self.file
            .sync_all()
            .map_err(|e| format!("failed to sync ledger record: {e}"))?;
        self.state.apply(rec)
    }
}

pub fn is_valid_run_id(id: &str) -> bool {
    id.len() == 32 && id.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

pub fn validate_idempotency_key(key: &str) -> Result<(), String> {
    if key.is_empty() || key.len() > MAX_IDEMPOTENCY_KEY_BYTES || !has_no_controls(key) {
        return Err("invalid --idempotency-key: must be 1..=128 non-control UTF-8 bytes".into());
    }
    Ok(())
}

pub fn generate_run_id() -> Result<String, String> {
    let mut raw = [0u8; 16];
    os_random_bytes(&mut raw)?;
    Ok(hex(&raw))
}

#[must_use]
pub fn now_utc_rfc3339() -> String {
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());
    let days = (secs / 86_400) as i64;
    let rem = secs % 86_400;
    let hour = rem / 3_600;
    let min = (rem % 3_600) / 60;
    let sec = rem % 60;
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = y + i64::from(m <= 2);
    format!("{year:04}-{m:02}-{d:02}T{hour:02}:{min:02}:{sec:02}Z")
}

#[must_use]
pub fn sink_target_budget(dest: &Destination) -> BudgetTarget {
    match dest {
        Destination::File(rel, ..) => BudgetTarget::Target(Target::File(rel.clone())),
        Destination::DbUpsert(conn, table, _) => {
            BudgetTarget::Target(Target::Db(conn.clone(), table.clone()))
        }
        Destination::Stdout => BudgetTarget::Stdout,
    }
}

#[must_use]
pub fn collect_run_budget_targets(program: &Program) -> BTreeSet<BudgetTarget> {
    program
        .sinks
        .iter()
        .map(|s| sink_target_budget(&s.ty.0))
        .collect()
}

#[must_use]
pub fn collect_program_releases(program: &Program, context: &Context) -> Vec<LedgerRelease> {
    let mut out = Vec::new();
    for sink in &program.sinks {
        let anc = plan_ancestors(program, sink.plan);
        for (plan_idx, reason, tags) in &context.approvals {
            if anc.contains(plan_idx) {
                out.push(LedgerRelease {
                    sink: sink.name.clone(),
                    plan: *plan_idx,
                    reason: reason.clone(),
                    tags: tags.clone(),
                });
            }
        }
    }
    out
}

pub(crate) fn open_ledger_file(path: &Path, write: bool) -> Result<(File, FileIdentity), String> {
    if path.as_os_str().is_empty() {
        return Err("ledger path must not be empty".into());
    }
    let parent = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let pmeta = fs::symlink_metadata(parent).map_err(|e| {
        format!(
            "failed to inspect ledger parent directory '{}': {e}",
            parent.display()
        )
    })?;
    if pmeta.file_type().is_symlink() || !pmeta.is_dir() {
        return Err(format!(
            "ledger parent '{}' must be a non-symlink directory",
            parent.display()
        ));
    }
    require_owner_only(&pmeta, parent, "ledger parent directory")?;

    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!("symlink forbidden for ledger '{}'", path.display()));
            }
            if !meta.is_file() {
                return Err(format!(
                    "ledger path '{}' is not a regular file",
                    path.display()
                ));
            }
            require_owner_only(&meta, path, "ledger file")?;
            check_single_link(&meta, path)?;
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            if !write {
                return Err("ledger file not found".into());
            }
        }
        Err(e) => {
            return Err(format!(
                "failed to inspect ledger '{}': {e}",
                path.display()
            ));
        }
    }

    let mut opts = OpenOptions::new();
    opts.read(true).write(write).create(write);
    #[cfg(unix)]
    opts.custom_flags(O_NOFOLLOW).mode(0o600);
    let file = opts
        .open(path)
        .map_err(|e| format!("failed to open ledger '{}': {e}", path.display()))?;
    let meta = file
        .metadata()
        .map_err(|e| format!("failed to stat ledger '{}': {e}", path.display()))?;
    if !meta.is_file() {
        return Err(format!(
            "ledger path '{}' is not a regular file",
            path.display()
        ));
    }
    require_owner_only(&meta, path, "ledger file")?;
    check_single_link(&meta, path)?;
    Ok((file, file_identity(&meta)))
}

#[cfg(unix)]
fn check_single_link(meta: &fs::Metadata, path: &Path) -> Result<(), String> {
    if meta.nlink() != 1 {
        return Err(format!(
            "ledger file '{}' must not be hardlinked (nlink={})",
            path.display(),
            meta.nlink()
        ));
    }
    Ok(())
}

#[cfg(not(unix))]
fn check_single_link(_meta: &fs::Metadata, _path: &Path) -> Result<(), String> {
    Ok(())
}

pub(crate) fn read_ledger_state(file: &mut File) -> Result<LedgerState, String> {
    file.seek(SeekFrom::Start(0))
        .map_err(|e| format!("failed to seek ledger: {e}"))?;
    let meta = file
        .metadata()
        .map_err(|e| format!("failed to stat ledger: {e}"))?;
    if meta.len() > MAX_LEDGER_BYTES {
        return Err("ledger file exceeds 128 MiB safety limit".into());
    }
    let mut raw = Vec::new();
    file.read_to_end(&mut raw)
        .map_err(|e| format!("failed to read ledger: {e}"))?;
    let text =
        String::from_utf8(raw).map_err(|_| "corrupt ledger: invalid UTF-8 bytes".to_owned())?;
    let mut state = LedgerState::default();
    for (idx, line) in text.split('\n').enumerate() {
        let trimmed = line.strip_suffix('\r').unwrap_or(line);
        if trimmed.is_empty() {
            continue;
        }
        let rec = parse_ledger_record(trimmed)
            .map_err(|e| format!("corrupt ledger at line {}: {e}", idx + 1))?;
        state.apply(rec)?;
    }
    Ok(state)
}

pub fn effective_ledger_path(cli: Option<PathBuf>) -> Result<Option<PathBuf>, String> {
    let env_ledger = env::var_os("DANA_LEDGER")
        .filter(|p| !p.is_empty())
        .map(PathBuf::from);
    if let (Some(c), Some(e)) = (&cli, &env_ledger)
        && c != e
    {
        return Err("conflicting --ledger flag and DANA_LEDGER environment variable".into());
    }
    Ok(cli.or(env_ledger))
}

fn unquote_budget_file_key(raw: &str) -> Option<String> {
    let inner = raw.strip_prefix('"')?.strip_suffix('"')?;
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next()? {
                '"' => out.push('"'),
                '\\' => out.push('\\'),
                'n' => out.push('\n'),
                'r' => out.push('\r'),
                't' => out.push('\t'),
                _ => return None,
            }
        } else {
            out.push(ch);
        }
    }
    Some(out)
}
