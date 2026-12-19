#![forbid(unsafe_code)]

use crate::db::postgres::upsert::PostgresUpsertTx;
use crate::db::sqlite::SqliteUpsertTx;
use crate::formats::fs_safe::require_owner_only;
use crate::runtime::fault::{FaultDecision, FaultKind, check_fault};
use crate::runtime::versions::sha256_file_nofollow;
use crate::vm::batch::ColumnBatch;
use dana_core::host::lock::EntryLock;
use dana_core::ir::Field;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

pub enum CommittedEffect {
    File {
        tmp_path: PathBuf,
        final_path: PathBuf,
        private: bool,
    },
    Sqlite(SqliteUpsertTx),
    SqliteDeferred {
        db_path: PathBuf,
        table: String,
        lock: EntryLock,
        fields: Vec<Field>,
        keys: Vec<String>,
        batches: Vec<ColumnBatch>,
    },
    Postgres(PostgresUpsertTx),
    Stdout {
        text: String,
        withheld: bool,
    },
    Skipped,
}

pub struct PendingCommits {
    created_tmps: Vec<PathBuf>,
    effects: Vec<Option<CommittedEffect>>,
    committed: bool,
}

pub struct CommitFailure {
    pub sink: Option<String>,
    pub detail: String,
}

impl PendingCommits {
    #[must_use]
    pub fn new(num_sinks: usize) -> Self {
        let mut effects = Vec::with_capacity(num_sinks);
        for _ in 0..num_sinks {
            effects.push(None);
        }
        Self {
            created_tmps: Vec::new(),
            effects,
            committed: false,
        }
    }

    pub fn register_tmp(&mut self, tmp: PathBuf) {
        self.created_tmps.push(tmp);
    }

    pub fn set_effect(&mut self, sink_idx: usize, eff: CommittedEffect) {
        if let Some(slot) = self.effects.get_mut(sink_idx) {
            *slot = Some(eff);
        }
    }

    pub fn rollback_and_cleanup(&mut self) {
        self.effects.clear();
        for p in self.created_tmps.drain(..) {
            let _ = fs::remove_file(&p);
        }
    }

    pub fn staged_file_digests(&self) -> Result<Vec<Option<String>>, String> {
        let mut out = Vec::with_capacity(self.effects.len());
        for maybe_eff in &self.effects {
            let digest = match maybe_eff {
                Some(CommittedEffect::File { tmp_path, .. }) => {
                    Some(sha256_file_nofollow(tmp_path)?.0)
                }
                _ => None,
            };
            out.push(digest);
        }
        Ok(out)
    }

    pub fn commit_all_with_hook<F>(
        mut self,
        sink_names: &[String],
        requires_export: bool,
        stdout_writer: Option<&mut dyn Write>,
        mut on_sink_committed: F,
    ) -> Result<String, CommitFailure>
    where
        F: FnMut(usize) -> Result<(), String>,
    {
        let mut deferred_stdout: Vec<(usize, String, bool)> = Vec::new();
        let effects = std::mem::take(&mut self.effects);
        for (idx, maybe_eff) in effects.into_iter().enumerate() {
            let sink = sink_names.get(idx).cloned();
            let Some(eff) = maybe_eff else {
                self.rollback_and_cleanup();
                return Err(CommitFailure {
                    sink,
                    detail: "internal runtime error: incomplete sink commit state".into(),
                });
            };
            match eff {
                CommittedEffect::Stdout { text, withheld } => {
                    deferred_stdout.push((idx, text, withheld));
                    continue;
                }
                CommittedEffect::Skipped => continue,
                other => {
                    if let Err(e) = self.commit_durable_effect(other) {
                        self.rollback_and_cleanup();
                        return Err(CommitFailure { sink, detail: e });
                    }
                }
            }
            if let Err(e) = on_sink_committed(idx) {
                self.rollback_and_cleanup();
                return Err(CommitFailure { sink, detail: e });
            }
        }
        let (out, has_visible_stdout) = self.flush_deferred_stdout(
            deferred_stdout,
            sink_names,
            stdout_writer,
            &mut on_sink_committed,
        )?;
        self.committed = true;
        self.created_tmps.clear();
        if requires_export && !has_visible_stdout {
            Ok("ok\n".to_owned())
        } else {
            Ok(out)
        }
    }

    fn commit_durable_effect(&mut self, eff: CommittedEffect) -> Result<(), String> {
        match eff {
            CommittedEffect::File {
                tmp_path,
                final_path,
                private,
            } => {
                commit_file_atomic(&tmp_path, &final_path, private)?;
                self.created_tmps.retain(|p| p != &tmp_path);
                Ok(())
            }
            CommittedEffect::Sqlite(tx) => tx.commit(),
            CommittedEffect::SqliteDeferred {
                db_path,
                table,
                lock,
                fields,
                keys,
                batches,
            } => {
                let mut tx = SqliteUpsertTx::begin(
                    &db_path,
                    dana_core::host::lock::DbEngine::Sqlite,
                    &table,
                    &lock,
                    &fields,
                    &keys,
                )?;
                for batch in &batches {
                    tx.write_batch(batch)?;
                }
                tx.commit()
            }
            CommittedEffect::Postgres(tx) => tx.commit(),
            CommittedEffect::Stdout { .. } | CommittedEffect::Skipped => Ok(()),
        }
    }

    fn flush_deferred_stdout<F>(
        &mut self,
        deferred_stdout: Vec<(usize, String, bool)>,
        sink_names: &[String],
        mut stdout_writer: Option<&mut dyn Write>,
        on_sink_committed: &mut F,
    ) -> Result<(String, bool), CommitFailure>
    where
        F: FnMut(usize) -> Result<(), String>,
    {
        let mut out = String::new();
        let mut has_visible_stdout = false;
        for (idx, text, withheld) in deferred_stdout {
            let sink = sink_names.get(idx).cloned();
            if !withheld {
                has_visible_stdout = true;
                if let Some(w) = stdout_writer.as_deref_mut() {
                    if let Err(e) = w.write_all(text.as_bytes()).and_then(|_| w.flush()) {
                        self.rollback_and_cleanup();
                        return Err(CommitFailure {
                            sink,
                            detail: format!("stdout write error: {e}"),
                        });
                    }
                } else {
                    out.push_str(&text);
                }
            }
            if let Err(e) = on_sink_committed(idx) {
                self.rollback_and_cleanup();
                return Err(CommitFailure { sink, detail: e });
            }
        }
        Ok((out, has_visible_stdout))
    }
}

impl Drop for PendingCommits {
    fn drop(&mut self) {
        if !self.committed {
            self.rollback_and_cleanup();
        }
    }
}

fn commit_file_atomic(tmp_path: &Path, final_path: &Path, private: bool) -> Result<(), String> {
    let meta = fs::symlink_metadata(tmp_path).map_err(|e| {
        format!(
            "failed to inspect staged file '{}': {e}",
            tmp_path.display()
        )
    })?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(format!("staged file '{}' invalid", tmp_path.display()));
    }
    if private {
        require_owner_only(&meta, tmp_path, "private staged file")?;
    }
    if let FaultDecision::Fail(msg) = check_fault(FaultKind::CommitRename) {
        return Err(msg);
    }
    fs::rename(tmp_path, final_path).map_err(|e| {
        format!(
            "failed to commit '{}' -> '{}': {e}",
            tmp_path.display(),
            final_path.display()
        )
    })
}
