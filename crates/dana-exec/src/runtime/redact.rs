#![forbid(unsafe_code)]

use crate::db::parse_postgres_uri;
use crate::formats::fs_safe::read_private_secret_file;
use crate::runtime::args::RunConfig;
use crate::secret::{SecretBuf, cleanse};
use dana_core::firewall::{
    FirewallRules, extract_pg_uri_file_paths, extract_raw_uri_password, is_postgres_uri,
    redact_uri_credentials, strip_trailing_slashes,
};
use dana_core::host::sanitize_display;
use std::path::Path;

fn add_host_path_to_rules(rules: &mut FirewallRules<SecretBuf>, path: &Path) {
    rules.add_raw_path(path);
    if let Ok(canon) = std::fs::canonicalize(path) {
        let cs = strip_trailing_slashes(&canon.to_string_lossy());
        if cs.len() > 1 {
            rules.add_path_str(cs);
        }
    }
}

fn add_secret_file_to_rules(rules: &mut FirewallRules<SecretBuf>, path: &Path) {
    add_host_path_to_rules(rules, path);
    if let Ok((mut bytes, _)) = read_private_secret_file(path) {
        rules.add_secret_value_with(&bytes, SecretBuf::new);
        cleanse(&mut bytes);
    }
}

fn add_db_secret_to_rules(rules: &mut FirewallRules<SecretBuf>, spec: &str) {
    let trimmed = spec.trim();
    if trimmed.is_empty() {
        return;
    }
    if !is_postgres_uri(trimmed) {
        add_host_path_to_rules(rules, Path::new(trimmed));
        return;
    }
    if let Some(raw_pw) = extract_raw_uri_password(trimmed) {
        rules.add_secret_value_with(raw_pw.as_bytes(), SecretBuf::new);
    }
    let (pw_files, cert_files) = extract_pg_uri_file_paths(trimmed);
    for path in pw_files {
        add_secret_file_to_rules(rules, &path);
    }
    for path in cert_files {
        add_host_path_to_rules(rules, &path);
    }
    if let Ok(uri) = parse_postgres_uri(trimmed)
        && let Some(pw) = &uri.password
    {
        rules.add_secret_value_with(pw.as_bytes(), SecretBuf::new);
    }
}

fn add_env_secrets_to_rules(rules: &mut FirewallRules<SecretBuf>) {
    for (k, v) in std::env::vars_os() {
        let key = k.to_string_lossy();
        if key.starts_with("DANA_SECRET_") {
            let mut bytes = v.to_string_lossy().into_owned().into_bytes();
            rules.add_secret_value_with(&bytes, SecretBuf::new);
            cleanse(&mut bytes);
        } else if key.starts_with("DANA_DB_") {
            let spec = v.to_string_lossy();
            add_db_secret_to_rules(rules, &spec);
        } else if matches!(key.as_ref(), "DANA_ROOT" | "DANA_LOCK" | "DANA_LEDGER") && !v.is_empty()
        {
            add_host_path_to_rules(rules, Path::new(&v));
        } else if key == "DANA_POLICY" && !v.is_empty() {
            for p in std::env::split_paths(&v) {
                if !p.as_os_str().is_empty() {
                    add_host_path_to_rules(rules, &p);
                }
            }
        }
    }
}

pub(crate) fn build_operator_secret_rules(cfg: &RunConfig) -> FirewallRules<SecretBuf> {
    let mut rules = FirewallRules::default();
    if let Some(root) = &cfg.root {
        add_host_path_to_rules(&mut rules, root);
    }
    if let Some(ledger) = &cfg.durability.ledger {
        add_host_path_to_rules(&mut rules, ledger);
    }
    if let Some(manifest) = &cfg.durability.input_manifest {
        add_host_path_to_rules(&mut rules, manifest);
    }
    for path in cfg.secret_files.values() {
        add_secret_file_to_rules(&mut rules, path);
    }
    for spec in cfg.db_bindings.values() {
        add_db_secret_to_rules(&mut rules, spec);
    }
    add_env_secrets_to_rules(&mut rules);
    rules
}

pub(crate) fn redact_operator_error_with(msg: &str, rules: &FirewallRules<SecretBuf>) -> String {
    let text = rules.scrub_error(msg);
    sanitize_display(&redact_uri_credentials(&text))
}

pub(crate) fn redact_operator_diagnostic_with(
    msg: &str,
    rules: &FirewallRules<SecretBuf>,
) -> String {
    rules.scrub_text(msg, true)
}
