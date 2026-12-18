#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

static CLUSTER_SEQ: AtomicUsize = AtomicUsize::new(1);

pub struct EphemeralPostgres {
    pub root: PathBuf,
    pub pgdata: PathBuf,
    pub pg_ctl: PathBuf,
    pub cert_path: PathBuf,
    pub port: u16,
    pub user: String,
    pub password: String,
    pub database: String,
}

impl EphemeralPostgres {
    pub fn start_or_skip() -> Result<Option<Self>, String> {
        let required = env::var("DANA_REQUIRE_POSTGRES").ok().as_deref() == Some("1");
        let Some((initdb, pg_ctl)) = locate_pg_binaries() else {
            if required {
                return Err(
                    "DANA_REQUIRE_POSTGRES=1 is set but initdb/pg_ctl were not found".into(),
                );
            }
            eprintln!("Skipping PostgreSQL checks: initdb/pg_ctl were not found");
            return Ok(None);
        };

        let seq = CLUSTER_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = env::temp_dir().join(format!("dana-pg-test-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).map_err(|e| format!("create temp dir failed: {e}"))?;
        let root = fs::canonicalize(&root).map_err(|e| format!("canonicalize failed: {e}"))?;
        let pgdata = root.join("pgdata");
        let sock_dir = root.join("sock");
        fs::create_dir_all(&sock_dir).map_err(|e| format!("create sock dir failed: {e}"))?;

        let cert_path = root.join("server.crt");
        let key_path = root.join("server.key");
        generate_self_signed_cert(&cert_path, &key_path)?;

        let user = "dana_test".to_owned();
        let password = "dana-scram-test-password-42".to_owned();
        let database = "postgres".to_owned();
        let pw_file = root.join("pwfile");
        fs::write(&pw_file, &password).map_err(|e| format!("write pwfile failed: {e}"))?;
        set_mode_0600(&pw_file)?;

        let init_out = Command::new(&initdb)
            .arg("-D")
            .arg(&pgdata)
            .arg("-U")
            .arg(&user)
            .arg(format!("--pwfile={}", pw_file.display()))
            .arg("--auth=scram-sha-256")
            .arg("--encoding=UTF8")
            .arg("--locale=C")
            .output()
            .map_err(|e| format!("failed to run initdb: {e}"))?;
        if !init_out.status.success() {
            return Err(format!(
                "initdb failed: {}",
                String::from_utf8_lossy(&init_out.stderr)
            ));
        }

        let listener = TcpListener::bind("127.0.0.1:0")
            .map_err(|e| format!("ephemeral port bind failed: {e}"))?;
        let port = listener
            .local_addr()
            .map_err(|e| format!("local_addr failed: {e}"))?
            .port();
        drop(listener);

        let conf = format!(
            "listen_addresses = '127.0.0.1'\n\
             port = {port}\n\
             unix_socket_directories = '{}'\n\
             ssl = on\n\
             ssl_cert_file = '{}'\n\
             ssl_key_file = '{}'\n\
             password_encryption = 'scram-sha-256'\n\
             fsync = off\n",
            escape_pg_conf(&sock_dir),
            escape_pg_conf(&cert_path),
            escape_pg_conf(&key_path),
        );
        let conf_path = pgdata.join("postgresql.conf");
        let mut existing = fs::read_to_string(&conf_path).unwrap_or_default();
        existing.push('\n');
        existing.push_str(&conf);
        fs::write(&conf_path, existing)
            .map_err(|e| format!("write postgresql.conf failed: {e}"))?;

        let hba = "hostssl all all 127.0.0.1/32 scram-sha-256\n\
                   hostnossl all all 127.0.0.1/32 scram-sha-256\n\
                   local all all trust\n";
        fs::write(pgdata.join("pg_hba.conf"), hba)
            .map_err(|e| format!("write pg_hba.conf failed: {e}"))?;

        let log_path = root.join("postgres.log");
        let start_out = Command::new(&pg_ctl)
            .arg("-D")
            .arg(&pgdata)
            .arg("-l")
            .arg(&log_path)
            .arg("-w")
            .arg("start")
            .output()
            .map_err(|e| format!("failed to run pg_ctl start: {e}"))?;
        if !start_out.status.success() {
            let log_txt = fs::read_to_string(&log_path).unwrap_or_default();
            return Err(format!(
                "pg_ctl start failed: {}\nlog:\n{log_txt}",
                String::from_utf8_lossy(&start_out.stderr)
            ));
        }

        Ok(Some(Self {
            root,
            pgdata,
            pg_ctl,
            cert_path,
            port,
            user,
            password,
            database,
        }))
    }

    #[must_use]
    pub fn uri_with_host_and_sslmode(&self, host: &str, sslmode: &str) -> String {
        format!(
            "postgres://{}:{}@{}:{}/{}?sslmode={}&sslrootcert={}",
            self.user,
            self.password,
            host,
            self.port,
            self.database,
            sslmode,
            percent_encode_query(&self.cert_path.to_string_lossy())
        )
    }

    #[must_use]
    pub fn uri_verify_full(&self) -> String {
        self.uri_with_host_and_sslmode("localhost", "verify-full")
    }
}

impl Drop for EphemeralPostgres {
    fn drop(&mut self) {
        let _ = Command::new(&self.pg_ctl)
            .arg("-D")
            .arg(&self.pgdata)
            .arg("-m")
            .arg("immediate")
            .arg("-w")
            .arg("stop")
            .output();
        let _ = fs::remove_dir_all(&self.root);
    }
}

pub fn generate_self_signed_cert(cert_path: &Path, key_path: &Path) -> Result<(), String> {
    let cfg_path = cert_path.with_extension("cnf");
    let cfg = "[req]\ndistinguished_name = dn\nx509_extensions = v3_ext\nprompt = no\n\n[dn]\nCN = localhost\n\n[v3_ext]\nbasicConstraints = critical,CA:FALSE\nkeyUsage = critical,digitalSignature,keyEncipherment\nextendedKeyUsage = serverAuth\nsubjectAltName = DNS:localhost,IP:127.0.0.1\n";
    fs::write(&cfg_path, cfg).map_err(|e| format!("failed to write openssl config: {e}"))?;
    let out_res = Command::new("openssl")
        .args([
            "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "2", "-config",
        ])
        .arg(&cfg_path)
        .args(["-extensions", "v3_ext", "-keyout"])
        .arg(key_path)
        .arg("-out")
        .arg(cert_path)
        .output();
    let _ = fs::remove_file(&cfg_path);
    let out = out_res.map_err(|e| format!("failed to run openssl: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "openssl cert generation failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    set_mode_0600(key_path)?;
    Ok(())
}

#[cfg(unix)]
pub fn set_mode_0600(path: &Path) -> Result<(), String> {
    fs::set_permissions(path, fs::Permissions::from_mode(0o600))
        .map_err(|e| format!("chmod 0600 failed: {e}"))
}

#[cfg(not(unix))]
pub fn set_mode_0600(_path: &Path) -> Result<(), String> {
    Ok(())
}

fn percent_encode_query(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~' | b'/') {
            out.push(b as char);
        } else {
            use std::fmt::Write as _;
            let _ = write!(out, "%{b:02X}");
        }
    }
    out
}

fn escape_pg_conf(path: &Path) -> String {
    path.display().to_string().replace('\'', "''")
}

#[cfg(unix)]
fn is_executable_file(path: &Path) -> bool {
    fs::metadata(path).is_ok_and(|m| m.is_file() && (m.permissions().mode() & 0o111) != 0)
}

#[cfg(not(unix))]
fn is_executable_file(path: &Path) -> bool {
    path.is_file()
}

fn push_pg_opt_dirs(parent: &str, dirs: &mut Vec<PathBuf>) {
    if let Ok(entries) = fs::read_dir(parent) {
        let mut versions: Vec<PathBuf> = entries
            .filter_map(Result::ok)
            .filter(|e| e.file_name().to_string_lossy().starts_with("postgresql"))
            .map(|e| e.path().join("bin"))
            .collect();
        versions.sort();
        versions.reverse();
        dirs.extend(versions);
    }
}

fn locate_pg_binaries() -> Option<(PathBuf, PathBuf)> {
    let mut dirs: Vec<PathBuf> = Vec::new();
    if let Some(path_os) = env::var_os("PATH") {
        dirs.extend(env::split_paths(&path_os));
    }
    push_pg_opt_dirs("/opt/homebrew/opt", &mut dirs);
    push_pg_opt_dirs("/usr/local/opt", &mut dirs);
    dirs.push(PathBuf::from(
        "/Applications/Postgres.app/Contents/Versions/latest/bin",
    ));
    if let Ok(entries) = fs::read_dir("/usr/lib/postgresql") {
        let mut versions: Vec<PathBuf> = entries
            .filter_map(Result::ok)
            .map(|e| e.path().join("bin"))
            .collect();
        versions.sort();
        versions.reverse();
        dirs.extend(versions);
    }
    for d in dirs {
        let initdb = d.join("initdb");
        let pg_ctl = d.join("pg_ctl");
        let postgres = d.join("postgres");
        if is_executable_file(&initdb)
            && is_executable_file(&pg_ctl)
            && is_executable_file(&postgres)
        {
            return Some((initdb, pg_ctl));
        }
    }
    None
}
