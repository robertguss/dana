#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

static SANDBOX_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Copy, Debug)]
pub struct SeedRng {
    state: u64,
}

impl SeedRng {
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn gen_range(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            return 0;
        }
        (self.next_u64() as usize) % bound
    }

    pub fn gen_i64_range(&mut self, lo: i64, hi_inclusive: i64) -> i64 {
        if hi_inclusive <= lo {
            return lo;
        }
        let span = (hi_inclusive as i128 - lo as i128 + 1) as u128;
        let off = (u128::from(self.next_u64()) % span) as i128;
        (lo as i128 + off) as i64
    }

    pub fn gen_bool(&mut self, num: usize, den: usize) -> bool {
        if den == 0 || num == 0 {
            return false;
        }
        self.gen_range(den) < num
    }

    pub fn shuffle<T>(&mut self, slice: &mut [T]) {
        if slice.len() < 2 {
            return;
        }
        for i in (1..slice.len()).rev() {
            let j = self.gen_range(i + 1);
            slice.swap(i, j);
        }
    }
}

pub struct TempSandbox {
    path: PathBuf,
}

impl TempSandbox {
    pub fn new(prefix: &str, seed: u64) -> Result<Self, String> {
        let seq = SANDBOX_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "dana_vopr_{prefix}_{}_{seed:016x}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)
            .map_err(|e| format!("failed to create sandbox '{}': {e}", dir.display()))?;
        #[cfg(unix)]
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700))
            .map_err(|e| format!("failed to chmod 0700 sandbox '{}': {e}", dir.display()))?;
        Ok(Self { path: dir })
    }

    #[must_use]
    pub fn path(&self) -> &Path {
        &self.path
    }

    #[must_use]
    pub fn join(&self, rel: &str) -> PathBuf {
        self.path.join(rel)
    }

    pub fn mkdir_private(&self, rel: &str) -> Result<PathBuf, String> {
        let p = self.path.join(rel);
        fs::create_dir_all(&p)
            .map_err(|e| format!("failed to create dir '{}': {e}", p.display()))?;
        #[cfg(unix)]
        fs::set_permissions(&p, fs::Permissions::from_mode(0o700))
            .map_err(|e| format!("failed to chmod 0700 dir '{}': {e}", p.display()))?;
        Ok(p)
    }

    pub fn write_private_file(&self, rel: &str, bytes: &[u8]) -> Result<PathBuf, String> {
        let p = self.path.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create parent '{}': {e}", parent.display()))?;
        }
        fs::write(&p, bytes).map_err(|e| format!("failed to write '{}': {e}", p.display()))?;
        #[cfg(unix)]
        fs::set_permissions(&p, fs::Permissions::from_mode(0o600))
            .map_err(|e| format!("failed to chmod 0600 '{}': {e}", p.display()))?;
        Ok(p)
    }
}

impl Drop for TempSandbox {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}
