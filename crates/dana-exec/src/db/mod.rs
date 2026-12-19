#![forbid(unsafe_code)]

pub mod postgres;
pub mod sqlite;
mod sqlite_conn;
pub mod sqlite_ext;
mod sqlite_lock;

use crate::formats::fs_safe::{FileIdentity, read_private_secret_file};
use crate::secret::SecretBuf;
use dana_core::firewall::hex_nibble;
pub use dana_core::firewall::{is_postgres_uri, redact_uri_credentials};
use dana_core::ir::Payload;
use std::collections::BTreeSet;
use std::fmt;
use std::fs;
use std::path::PathBuf;
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SqlDialect {
    Postgres,
}

impl SqlDialect {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Postgres => "postgres",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SqlParam {
    Null,
    Int(i64),
    Decimal(i128),
    Float(u64),
    Bool(bool),
    Text(String),
    Bytes(Vec<u8>),
    Date(i32),
    Timestamp(i64),
    Duration(i64),
}

impl SqlParam {
    #[must_use]
    pub fn from_payload(p: &Payload) -> Self {
        match p {
            Payload::None => Self::Null,
            Payload::Int(v) => Self::Int(*v),
            Payload::Decimal(v) => Self::Decimal(*v),
            Payload::Float(v) => Self::Float(*v),
            Payload::Bool(v) => Self::Bool(*v),
            Payload::Text(v) => Self::Text(v.clone()),
            Payload::Bytes(v) => Self::Bytes(v.clone()),
            Payload::Date(v) => Self::Date(*v),
            Payload::Timestamp(v) => Self::Timestamp(*v),
            Payload::Duration(v) => Self::Duration(*v),
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum SslMode {
    Disable,
    Prefer,
    Require,
    VerifyCa,
    #[default]
    VerifyFull,
}

impl SslMode {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.to_ascii_lowercase().as_str() {
            "disable" => Ok(Self::Disable),
            "prefer" => Ok(Self::Prefer),
            "require" => Ok(Self::Require),
            "verify-ca" => Ok(Self::VerifyCa),
            "verify-full" => Ok(Self::VerifyFull),
            other => Err(format!(
                "unsupported sslmode '{other}' (expected disable, prefer, require, verify-ca, or verify-full)"
            )),
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum PgChannelBinding {
    Disable,
    #[default]
    Prefer,
    Require,
}

impl PgChannelBinding {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.to_ascii_lowercase().as_str() {
            "disable" => Ok(Self::Disable),
            "prefer" => Ok(Self::Prefer),
            "require" => Ok(Self::Require),
            other => Err(format!(
                "unsupported channel_binding '{other}' (expected disable, prefer, or require)"
            )),
        }
    }
}

#[derive(Clone)]
pub struct PostgresUri {
    pub host: String,
    pub port: u16,
    pub user: String,
    pub password: Option<Rc<SecretBuf>>,
    pub password_file_identity: Option<(PathBuf, FileIdentity)>,
    pub database: String,
    pub sslmode: SslMode,
    pub sslrootcert: Option<String>,
    pub sslcert: Option<String>,
    pub sslkey: Option<Rc<SecretBuf>>,
    pub sslkey_file_identity: Option<(PathBuf, FileIdentity)>,
    pub channel_binding: PgChannelBinding,
    pub search_path: Option<String>,
    pub connect_timeout_secs: Option<u64>,
    pub io_timeout_secs: Option<u64>,
}

impl PartialEq for PostgresUri {
    fn eq(&self, other: &Self) -> bool {
        let pw_eq = match (&self.password, &other.password) {
            (Some(a), Some(b)) => a.as_bytes() == b.as_bytes(),
            (None, None) => true,
            _ => false,
        };
        let key_eq = match (&self.sslkey, &other.sslkey) {
            (Some(a), Some(b)) => a.as_bytes() == b.as_bytes(),
            (None, None) => true,
            _ => false,
        };
        self.host == other.host
            && self.port == other.port
            && self.user == other.user
            && pw_eq
            && self.database == other.database
            && self.sslmode == other.sslmode
            && self.sslrootcert == other.sslrootcert
            && self.sslcert == other.sslcert
            && key_eq
            && self.channel_binding == other.channel_binding
            && self.search_path == other.search_path
            && self.connect_timeout_secs == other.connect_timeout_secs
            && self.io_timeout_secs == other.io_timeout_secs
    }
}

impl Eq for PostgresUri {}

impl fmt::Debug for PostgresUri {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PostgresUri")
            .field("host", &self.host)
            .field("port", &self.port)
            .field("user", &self.user)
            .field(
                "password",
                &self.password.as_ref().map(|_| "[REDACTED:secret]"),
            )
            .field("database", &self.database)
            .field("sslmode", &self.sslmode)
            .field("sslrootcert", &self.sslrootcert)
            .field("sslcert", &self.sslcert)
            .field("sslkey", &self.sslkey.as_ref().map(|_| "[REDACTED:secret]"))
            .field("channel_binding", &self.channel_binding)
            .field("search_path", &self.search_path)
            .field("connect_timeout_secs", &self.connect_timeout_secs)
            .field("io_timeout_secs", &self.io_timeout_secs)
            .finish()
    }
}

#[derive(Clone, Debug)]
pub enum DbBinding {
    SqlitePath(PathBuf),
    PostgresUri(Box<PostgresUri>),
}

struct ParsedPgQuery {
    sslmode: SslMode,
    sslrootcert: Option<String>,
    sslcert: Option<String>,
    sslkey_path: Option<PathBuf>,
    channel_binding: PgChannelBinding,
    search_path: Option<String>,
    connect_timeout_secs: Option<u64>,
    io_timeout_secs: Option<u64>,
    password_file: Option<PathBuf>,
}

fn require_non_empty_pg_param(val: String, name: &str) -> Result<String, String> {
    if val.is_empty() {
        return Err(format!("empty {name} in PostgreSQL URI"));
    }
    Ok(val)
}

fn parse_positive_pg_timeout(val: &str, name: &str) -> Result<u64, String> {
    let secs = val
        .parse::<u64>()
        .map_err(|_| format!("invalid {name} in PostgreSQL URI"))?;
    if secs == 0 {
        return Err(format!("{name} must be at least 1 second"));
    }
    Ok(secs)
}

fn parse_pg_query_params(
    query_part: Option<&str>,
    user: &mut String,
    database: &mut String,
) -> Result<ParsedPgQuery, String> {
    let mut parsed = ParsedPgQuery {
        sslmode: SslMode::VerifyFull,
        sslrootcert: None,
        sslcert: None,
        sslkey_path: None,
        channel_binding: PgChannelBinding::Prefer,
        search_path: None,
        connect_timeout_secs: None,
        io_timeout_secs: None,
        password_file: None,
    };
    let Some(q) = query_part else {
        return Ok(parsed);
    };
    let mut seen_params: BTreeSet<String> = BTreeSet::new();
    for pair in q.split('&') {
        if pair.is_empty() {
            continue;
        }
        let (k_raw, v_raw) = pair.split_once('=').unwrap_or((pair, ""));
        let key = percent_decode(k_raw)?;
        let val = percent_decode(v_raw)?;
        if !seen_params.insert(key.clone()) {
            return Err(format!("duplicate PostgreSQL URI parameter '{key}'"));
        }
        match key.as_str() {
            "sslmode" => parsed.sslmode = SslMode::parse(&val)?,
            "sslrootcert" => {
                parsed.sslrootcert = Some(require_non_empty_pg_param(val, "sslrootcert")?);
            }
            "sslcert" => {
                parsed.sslcert = Some(require_non_empty_pg_param(val, "sslcert")?);
            }
            "sslkey" => {
                parsed.sslkey_path =
                    Some(PathBuf::from(require_non_empty_pg_param(val, "sslkey")?));
            }
            "channel_binding" => parsed.channel_binding = PgChannelBinding::parse(&val)?,
            "connect_timeout" => {
                parsed.connect_timeout_secs =
                    Some(parse_positive_pg_timeout(&val, "connect_timeout")?);
            }
            "io_timeout" => {
                parsed.io_timeout_secs = Some(parse_positive_pg_timeout(&val, "io_timeout")?);
            }
            "search_path" => {
                parsed.search_path = Some(require_non_empty_pg_param(val, "search_path")?);
            }
            "user" => {
                let val = require_non_empty_pg_param(val, "user")?;
                if !user.is_empty() && *user != val {
                    return Err("conflicting user in PostgreSQL URI authority and query".into());
                }
                *user = val;
            }
            "dbname" => {
                let val = require_non_empty_pg_param(val, "dbname")?;
                if !database.is_empty() && *database != val {
                    return Err("conflicting database in PostgreSQL URI path and query".into());
                }
                *database = val;
            }
            "password_file" => {
                parsed.password_file = Some(PathBuf::from(require_non_empty_pg_param(
                    val,
                    "password_file",
                )?));
            }
            "password" => {
                return Err(
                    "password query parameter is unsupported in PostgreSQL URI; use password_file"
                        .into(),
                );
            }
            other => {
                return Err(format!("unsupported PostgreSQL URI parameter '{other}'"));
            }
        }
    }
    Ok(parsed)
}

fn validate_pg_tls_options(q: &ParsedPgQuery) -> Result<(), String> {
    if q.sslrootcert.is_some() && !matches!(q.sslmode, SslMode::VerifyCa | SslMode::VerifyFull) {
        return Err(
            "sslrootcert requires sslmode=verify-ca or sslmode=verify-full in PostgreSQL URI"
                .into(),
        );
    }
    if q.sslcert.is_some() != q.sslkey_path.is_some() {
        return Err("sslcert and sslkey must both be specified for PostgreSQL mTLS".into());
    }
    if q.sslcert.is_some() && q.sslmode == SslMode::Disable {
        return Err("sslcert/sslkey cannot be used with sslmode=disable".into());
    }
    Ok(())
}

struct LoadedPgSecrets {
    sslkey: Option<Rc<SecretBuf>>,
    sslkey_file_identity: Option<(PathBuf, FileIdentity)>,
    password_file_identity: Option<(PathBuf, FileIdentity)>,
}

fn load_pg_uri_secret_files(
    sslkey_path: Option<PathBuf>,
    password_file: Option<PathBuf>,
    password: &mut Option<Rc<SecretBuf>>,
) -> Result<LoadedPgSecrets, String> {
    let mut sslkey: Option<Rc<SecretBuf>> = None;
    let mut sslkey_file_identity = None;
    if let Some(kp) = sslkey_path {
        let (raw_key, id) = read_private_secret_file(&kp)?;
        let canon = fs::canonicalize(&kp).unwrap_or(kp);
        sslkey_file_identity = Some((canon, id));
        sslkey = Some(Rc::new(SecretBuf::new(raw_key)));
    }

    let mut password_file_identity = None;
    if let Some(pf) = password_file {
        if password.is_some() {
            return Err("PostgreSQL URI specifies both inline password and password_file".into());
        }
        let (mut raw_pw, id) = read_private_secret_file(&pf)?;
        let canon = fs::canonicalize(&pf).unwrap_or(pf);
        password_file_identity = Some((canon, id));
        while matches!(raw_pw.last(), Some(b'\n' | b'\r')) {
            raw_pw.pop();
        }
        *password = Some(Rc::new(SecretBuf::new(raw_pw)));
    }
    Ok(LoadedPgSecrets {
        sslkey,
        sslkey_file_identity,
        password_file_identity,
    })
}

pub fn parse_postgres_uri(raw: &str) -> Result<PostgresUri, String> {
    let trimmed = raw.trim();
    if trimmed.contains('#') {
        return Err("PostgreSQL URI fragment is unsupported".into());
    }
    let rest = trimmed
        .strip_prefix("postgres://")
        .or_else(|| trimmed.strip_prefix("postgresql://"))
        .ok_or_else(|| {
            format!(
                "invalid PostgreSQL URI scheme in '{}'",
                redact_uri_credentials(trimmed)
            )
        })?;

    let (before_query, query_part) = match rest.split_once('?') {
        Some((a, q)) => (a, Some(q)),
        None => (rest, None),
    };
    let (authority, path_part) = match before_query.split_once('/') {
        Some((a, p)) => (a, Some(p)),
        None => (before_query, None),
    };
    let (userinfo, hostport) = match authority.rsplit_once('@') {
        Some((u, h)) => (Some(u), h),
        None => (None, authority),
    };

    let (mut user, mut password) = if let Some(ui) = userinfo {
        match ui.split_once(':') {
            Some((u, p)) => {
                let u_dec = percent_decode(u)?;
                let p_dec = percent_decode(p)?;
                (u_dec, Some(Rc::new(SecretBuf::new(p_dec.into_bytes()))))
            }
            None => (percent_decode(ui)?, None),
        }
    } else {
        (String::new(), None)
    };

    let (host, port) = parse_host_port(hostport)?;
    if host.is_empty() {
        return Err("PostgreSQL URI missing host".into());
    }

    let mut database = match path_part {
        Some(p) if !p.is_empty() => percent_decode(p)?,
        _ => String::new(),
    };

    let q = parse_pg_query_params(query_part, &mut user, &mut database)?;
    validate_pg_tls_options(&q)?;
    let secrets = load_pg_uri_secret_files(q.sslkey_path, q.password_file, &mut password)?;

    if user.is_empty() {
        user = std::env::var("PGUSER")
            .or_else(|_| std::env::var("USER"))
            .unwrap_or_else(|_| "postgres".to_owned());
    }
    if database.is_empty() {
        database = user.clone();
    }

    Ok(PostgresUri {
        host,
        port,
        user,
        password,
        password_file_identity: secrets.password_file_identity,
        database,
        sslmode: q.sslmode,
        sslrootcert: q.sslrootcert,
        sslcert: q.sslcert,
        sslkey: secrets.sslkey,
        sslkey_file_identity: secrets.sslkey_file_identity,
        channel_binding: q.channel_binding,
        search_path: q.search_path,
        connect_timeout_secs: q.connect_timeout_secs,
        io_timeout_secs: q.io_timeout_secs,
    })
}

fn parse_host_port(hostport: &str) -> Result<(String, u16), String> {
    if let Some(rest) = hostport.strip_prefix('[') {
        let Some((ip, after)) = rest.split_once(']') else {
            return Err("unclosed IPv6 bracket in PostgreSQL URI".into());
        };
        let port = if let Some(p_str) = after.strip_prefix(':') {
            let p = p_str
                .parse::<u16>()
                .map_err(|_| "invalid PostgreSQL port".to_owned())?;
            if p == 0 {
                return Err("PostgreSQL port must be non-zero".into());
            }
            p
        } else if after.is_empty() {
            5432
        } else {
            return Err("invalid characters after IPv6 host in PostgreSQL URI".into());
        };
        return Ok((ip.to_owned(), port));
    }
    match hostport.rsplit_once(':') {
        Some((h, p_str)) => {
            let port = p_str
                .parse::<u16>()
                .map_err(|_| "invalid PostgreSQL port".to_owned())?;
            if port == 0 {
                return Err("PostgreSQL port must be non-zero".into());
            }
            Ok((percent_decode(h)?, port))
        }
        None => Ok((percent_decode(hostport)?, 5432)),
    }
}

fn percent_decode(input: &str) -> Result<String, String> {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            if i + 2 >= bytes.len() {
                return Err("truncated percent-escape in PostgreSQL URI".into());
            }
            let hi = hex_nibble(bytes[i + 1])
                .ok_or_else(|| "invalid percent-escape in PostgreSQL URI".to_owned())?;
            let lo = hex_nibble(bytes[i + 2])
                .ok_or_else(|| "invalid percent-escape in PostgreSQL URI".to_owned())?;
            out.push((hi << 4) | lo);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).map_err(|_| "invalid UTF-8 in PostgreSQL URI".to_owned())
}

pub fn quote_sql_ident(ident: &str) -> Result<String, String> {
    if ident.is_empty() || ident.contains('\0') {
        return Err("invalid SQL identifier".into());
    }
    let mut out = String::with_capacity(ident.len() + 2);
    out.push('"');
    for ch in ident.chars() {
        if ch == '"' {
            out.push('"');
        }
        out.push(ch);
    }
    out.push('"');
    Ok(out)
}

pub fn split_pg_table_ref(table: &str) -> (Option<&str>, &str) {
    if let Some((schema, name)) = table.split_once('.')
        && !schema.is_empty()
        && !name.is_empty()
        && !name.contains('.')
    {
        return (Some(schema), name);
    }
    (None, table)
}

pub fn quote_pg_table_ref(table: &str) -> Result<String, String> {
    match split_pg_table_ref(table) {
        (Some(schema), name) => Ok(format!(
            "{}.{}",
            quote_sql_ident(schema)?,
            quote_sql_ident(name)?
        )),
        (None, name) => quote_sql_ident(name),
    }
}
