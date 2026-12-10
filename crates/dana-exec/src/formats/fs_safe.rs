#![forbid(unsafe_code)]

use dana_core::host::is_valid_rel_path;
use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::Write;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt};

#[cfg(target_os = "macos")]
const O_NOFOLLOW: i32 = 0x0100;
#[cfg(target_os = "macos")]
const O_NONBLOCK: i32 = 0x0004;
#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "x86_64",
        target_arch = "x86",
        target_arch = "riscv64",
        target_arch = "s390x"
    )
))]
const O_NOFOLLOW: i32 = 0o400000;
#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64"
    )
))]
const O_NOFOLLOW: i32 = 0o100000;
#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "x86_64",
        target_arch = "x86",
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "riscv64",
        target_arch = "s390x",
        target_arch = "powerpc",
        target_arch = "powerpc64"
    )
))]
const O_NONBLOCK: i32 = 0o4000;
#[cfg(not(any(target_os = "macos", target_os = "linux")))]
const O_NOFOLLOW: i32 = 0;
#[cfg(not(any(target_os = "macos", target_os = "linux")))]
const O_NONBLOCK: i32 = 0;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FileIdentity {
    pub dev: u64,
    pub ino: u64,
}

#[cfg(unix)]
fn file_identity(meta: &fs::Metadata) -> FileIdentity {
    FileIdentity {
        dev: meta.dev(),
        ino: meta.ino(),
    }
}

#[cfg(not(unix))]
fn file_identity(_meta: &fs::Metadata) -> FileIdentity {
    FileIdentity { dev: 0, ino: 0 }
}

#[cfg(unix)]
fn require_owner_only(meta: &fs::Metadata, path: &Path, kind: &str) -> Result<(), String> {
    let mode = meta.mode() & 0o777;
    if (mode & 0o077) != 0 {
        return Err(format!(
            "{kind} '{}' has insecure permissions {:04o}; require owner-only (0700 dir / 0600 file)",
            path.display(),
            mode
        ));
    }
    Ok(())
}

#[cfg(not(unix))]
fn require_owner_only(_meta: &fs::Metadata, _path: &Path, _kind: &str) -> Result<(), String> {
    Ok(())
}

fn open_readonly_nofollow(path: &Path) -> Result<File, String> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    opts.custom_flags(O_NOFOLLOW | O_NONBLOCK);
    let file = opts
        .open(path)
        .map_err(|e| format!("failed to open '{}': {e}", path.display()))?;
    let meta = file
        .metadata()
        .map_err(|e| format!("failed to stat '{}': {e}", path.display()))?;
    if !meta.is_file() {
        return Err(format!("path '{}' is not a regular file", path.display()));
    }
    Ok(file)
}

pub struct HostFs {
    root: PathBuf,
}

impl HostFs {
    pub fn new(root: &Path) -> Result<Self, String> {
        let meta = fs::metadata(root)
            .map_err(|e| format!("failed to inspect root '{}': {e}", root.display()))?;
        if !meta.is_dir() {
            return Err(format!("root '{}' is not a directory", root.display()));
        }
        let canon = fs::canonicalize(root)
            .map_err(|e| format!("failed to canonicalize root '{}': {e}", root.display()))?;
        Ok(Self { root: canon })
    }

    #[must_use]
    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn resolve_existing_no_symlinks(
        &self,
        rel: &str,
    ) -> Result<(PathBuf, FileIdentity), String> {
        let segs = validate_rel_segments(rel)?;
        let mut cur = self.root.clone();
        for (idx, seg) in segs.iter().enumerate() {
            cur.push(seg);
            let meta = fs::symlink_metadata(&cur)
                .map_err(|e| format!("missing or inaccessible path '{}': {e}", cur.display()))?;
            if meta.file_type().is_symlink() {
                return Err(format!("symlink forbidden at '{}'", cur.display()));
            }
            let is_last = idx + 1 == segs.len();
            if is_last {
                if !meta.is_file() {
                    return Err(format!("path '{}' is not a regular file", cur.display()));
                }
                return Ok((cur, file_identity(&meta)));
            } else if !meta.is_dir() {
                return Err(format!("path '{}' is not a directory", cur.display()));
            }
        }
        Err("empty relative path".into())
    }

    pub fn open_read(&self, rel: &str) -> Result<(File, PathBuf, FileIdentity), String> {
        let (path, meta_id) = self.resolve_existing_no_symlinks(rel)?;
        let file = open_readonly_nofollow(&path)?;
        let opened_meta = file
            .metadata()
            .map_err(|e| format!("failed to stat '{}': {e}", path.display()))?;
        if !opened_meta.is_file() || file_identity(&opened_meta) != meta_id {
            return Err(format!(
                "file identity changed during open of '{}'",
                path.display()
            ));
        }
        Ok((file, path, meta_id))
    }

    pub fn resolve_write_target(
        &self,
        rel: &str,
        private: bool,
    ) -> Result<(PathBuf, Option<FileIdentity>), String> {
        let segs = validate_rel_segments(rel)?;
        if private {
            let root_meta = fs::symlink_metadata(&self.root)
                .map_err(|e| format!("failed to stat root '{}': {e}", self.root.display()))?;
            require_owner_only(&root_meta, &self.root, "private root directory")?;
        }
        let mut cur = self.root.clone();
        for (idx, seg) in segs.iter().enumerate() {
            cur.push(seg);
            let is_last = idx + 1 == segs.len();
            match fs::symlink_metadata(&cur) {
                Ok(meta) => {
                    if meta.file_type().is_symlink() {
                        return Err(format!("symlink forbidden at '{}'", cur.display()));
                    }
                    if is_last {
                        if !meta.is_file() {
                            return Err(format!(
                                "destination '{}' is not a regular file",
                                cur.display()
                            ));
                        }
                        if private {
                            require_owner_only(&meta, &cur, "private file")?;
                        }
                        return Ok((cur, Some(file_identity(&meta))));
                    }
                    if !meta.is_dir() {
                        return Err(format!("parent '{}' is not a directory", cur.display()));
                    }
                    if private {
                        require_owner_only(&meta, &cur, "private directory")?;
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    if is_last {
                        return Ok((cur, None));
                    }
                    let mut db = DirBuilder::new();
                    #[cfg(unix)]
                    db.mode(if private { 0o700 } else { 0o755 });
                    db.create(&cur).map_err(|err| {
                        format!("failed to create directory '{}': {err}", cur.display())
                    })?;
                    let meta = fs::symlink_metadata(&cur).map_err(|err| {
                        format!(
                            "failed to stat created directory '{}': {err}",
                            cur.display()
                        )
                    })?;
                    if meta.file_type().is_symlink() || !meta.is_dir() {
                        return Err(format!("invalid directory created at '{}'", cur.display()));
                    }
                    if private {
                        #[cfg(unix)]
                        fs::set_permissions(&cur, fs::Permissions::from_mode(0o700)).map_err(
                            |err| format!("chmod 0700 '{}' failed: {err}", cur.display()),
                        )?;
                        let updated = fs::symlink_metadata(&cur).map_err(|err| {
                            format!("failed to verify directory '{}': {err}", cur.display())
                        })?;
                        require_owner_only(&updated, &cur, "private directory")?;
                    }
                }
                Err(e) => {
                    return Err(format!("failed to inspect '{}': {e}", cur.display()));
                }
            }
        }
        Err("empty relative path".into())
    }

    pub fn stage_write(&self, rel: &str, private: bool) -> Result<StagedFile, String> {
        let (final_path, _) = self.resolve_write_target(rel, private)?;
        let parent = final_path
            .parent()
            .ok_or_else(|| "destination has no parent directory".to_owned())?;
        if private {
            let pmeta = fs::symlink_metadata(parent)
                .map_err(|e| format!("failed to stat parent '{}': {e}", parent.display()))?;
            if pmeta.file_type().is_symlink() || !pmeta.is_dir() {
                return Err(format!("invalid parent directory '{}'", parent.display()));
            }
            require_owner_only(&pmeta, parent, "private parent directory")?;
        }
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_name = format!(".dana.tmp.{}.{seq}", std::process::id());
        let tmp_path = parent.join(tmp_name);

        let mut opts = OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        opts.custom_flags(O_NOFOLLOW)
            .mode(if private { 0o600 } else { 0o644 });
        let file = opts
            .open(&tmp_path)
            .map_err(|e| format!("failed to create staged file '{}': {e}", tmp_path.display()))?;

        if private {
            #[cfg(unix)]
            {
                file.set_permissions(fs::Permissions::from_mode(0o600))
                    .map_err(|e| format!("chmod 0600 '{}' failed: {e}", tmp_path.display()))?;
                let meta = file.metadata().map_err(|e| {
                    format!("stat staged file '{}' failed: {e}", tmp_path.display())
                })?;
                require_owner_only(&meta, &tmp_path, "private staged file")?;
            }
        }
        Ok(StagedFile {
            file: Some(file),
            tmp_path,
            final_path,
            private,
            committed: false,
        })
    }
}

pub struct StagedFile {
    file: Option<File>,
    tmp_path: PathBuf,
    final_path: PathBuf,
    private: bool,
    committed: bool,
}

impl StagedFile {
    pub fn file_mut(&mut self) -> Result<&mut File, String> {
        self.file
            .as_mut()
            .ok_or_else(|| "staged file already finalized".to_owned())
    }

    pub fn into_inner_writer(mut self) -> Result<(File, PathBuf, PathBuf, bool), String> {
        let f = self
            .file
            .take()
            .ok_or_else(|| "staged file missing".to_owned())?;
        let tmp = std::mem::take(&mut self.tmp_path);
        let fin = std::mem::take(&mut self.final_path);
        let priv_flag = self.private;
        self.committed = true;
        Ok((f, tmp, fin, priv_flag))
    }

    pub fn prepare_commit(&mut self) -> Result<(), String> {
        if let Some(f) = self.file.as_mut() {
            f.flush()
                .map_err(|e| format!("flush '{}' failed: {e}", self.tmp_path.display()))?;
            f.sync_all()
                .map_err(|e| format!("fsync '{}' failed: {e}", self.tmp_path.display()))?;
        }
        self.file.take();
        if self.private {
            let meta = fs::symlink_metadata(&self.tmp_path)
                .map_err(|e| format!("stat '{}' failed: {e}", self.tmp_path.display()))?;
            if meta.file_type().is_symlink() || !meta.is_file() {
                return Err("staged file is not a regular file".into());
            }
            require_owner_only(&meta, &self.tmp_path, "private staged file")?;
        }
        Ok(())
    }

    pub fn commit(mut self) -> Result<(), String> {
        self.prepare_commit()?;
        fs::rename(&self.tmp_path, &self.final_path).map_err(|e| {
            format!(
                "failed to commit '{}' -> '{}': {e}",
                self.tmp_path.display(),
                self.final_path.display()
            )
        })?;
        self.committed = true;
        Ok(())
    }
}

impl Drop for StagedFile {
    fn drop(&mut self) {
        self.file.take();
        if !self.committed && !self.tmp_path.as_os_str().is_empty() {
            let _ = fs::remove_file(&self.tmp_path);
        }
    }
}

pub fn read_private_secret_file(path: &Path) -> Result<(Vec<u8>, FileIdentity), String> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| format!("failed to inspect secret file '{}': {e}", path.display()))?;
    if meta.file_type().is_symlink() {
        return Err(format!(
            "symlink forbidden for secret file '{}'",
            path.display()
        ));
    }
    if !meta.is_file() {
        return Err(format!(
            "secret path '{}' is not a regular file",
            path.display()
        ));
    }
    require_owner_only(&meta, path, "secret file")?;
    let expected_id = file_identity(&meta);
    let mut file = open_readonly_nofollow(path)?;
    let opened_meta = file
        .metadata()
        .map_err(|e| format!("failed to stat secret file '{}': {e}", path.display()))?;
    if file_identity(&opened_meta) != expected_id {
        return Err(format!(
            "secret file '{}' changed during open",
            path.display()
        ));
    }
    require_owner_only(&opened_meta, path, "secret file")?;
    let mut bytes = Vec::new();
    std::io::Read::read_to_end(&mut file, &mut bytes)
        .map_err(|e| format!("failed to read secret file '{}': {e}", path.display()))?;
    Ok((bytes, expected_id))
}

pub fn resolve_host_sqlite_path(path: &Path) -> Result<(String, FileIdentity), String> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        format!(
            "failed to inspect SQLite database '{}': {e}",
            path.display()
        )
    })?;
    if meta.file_type().is_symlink() {
        return Err(format!(
            "symlink forbidden for SQLite database '{}'",
            path.display()
        ));
    }
    if !meta.is_file() {
        return Err(format!(
            "SQLite database '{}' is not a regular file",
            path.display()
        ));
    }
    let id = file_identity(&meta);
    let file_name = path
        .file_name()
        .ok_or_else(|| format!("SQLite path '{}' has no file name", path.display()))?;
    let parent = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let canon_parent = fs::canonicalize(parent).map_err(|e| {
        format!(
            "failed to canonicalize SQLite parent directory '{}': {e}",
            parent.display()
        )
    })?;
    let resolved = canon_parent.join(file_name);
    let s = resolved
        .to_str()
        .ok_or_else(|| "SQLite path is not valid UTF-8".to_owned())?;
    Ok((s.to_owned(), id))
}

pub fn host_file_identity(path: &Path) -> Option<FileIdentity> {
    let meta = fs::symlink_metadata(path).ok()?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return None;
    }
    Some(file_identity(&meta))
}

fn validate_rel_segments(rel: &str) -> Result<Vec<&str>, String> {
    if !is_valid_rel_path(rel) {
        return Err(format!("invalid or unsafe relative file path '{rel}'"));
    }
    let p = Path::new(rel);
    let mut segs = Vec::new();
    for comp in p.components() {
        match comp {
            Component::Normal(s) => {
                let st = s
                    .to_str()
                    .ok_or_else(|| "non-UTF-8 path segment".to_owned())?;
                segs.push(st);
            }
            _ => return Err(format!("unsafe path component in '{rel}'")),
        }
    }
    if segs.is_empty() {
        return Err(format!("empty relative file path '{rel}'"));
    }
    Ok(segs)
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::process::Command;

    #[test]
    fn open_readonly_nofollow_rejects_fifo_without_blocking() -> Result<(), Box<dyn std::error::Error>> {
        let dir = std::env::temp_dir().join(format!(
            "dana_fs_safe_fifo_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        let fifo = dir.join("trap.fifo");
        let st = Command::new("mkfifo").arg(&fifo).status()?;
        assert!(st.success(), "mkfifo failed");

        let direct_err = open_readonly_nofollow(&fifo)
            .err()
            .ok_or("FIFO open_readonly_nofollow must return Err immediately")?;
        assert!(direct_err.contains("not a regular file"), "{direct_err}");

        let host = HostFs::new(&dir)?;
        let host_err = host
            .open_read("trap.fifo")
            .err()
            .ok_or("HostFs::open_read on FIFO must fail immediately")?;
        assert!(host_err.contains("not a regular file"), "{host_err}");

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }
}
