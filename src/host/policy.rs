#![forbid(unsafe_code)]
use super::{
    HostError, Scanner, has_no_controls, is_ident, is_supported_file_path, is_valid_digest_hex,
    is_valid_https_host, is_valid_https_path, validate_source_utf8,
};
use crate::ir::{Grant, Target};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HttpsGrant {
    pub query_keys: BTreeSet<String>,
    pub tags: BTreeSet<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseGrant {
    pub coarser: BTreeSet<String>,
    pub tags: BTreeSet<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Policy {
    pub min_group_size: usize,
    pub forbid_manual_declassify: bool,
    pub read: BTreeMap<Target, BTreeSet<String>>,
    pub write: BTreeMap<Target, BTreeSet<String>>,
    pub export: BTreeMap<Target, BTreeSet<String>>,
    pub https: BTreeMap<(String, String, Option<String>), HttpsGrant>,
    pub secrets: BTreeSet<String>,
    pub releases: BTreeMap<(String, String), ReleaseGrant>,
}

impl Default for Policy {
    fn default() -> Self {
        Self {
            min_group_size: 5,
            forbid_manual_declassify: false,
            read: BTreeMap::new(),
            write: BTreeMap::new(),
            export: BTreeMap::new(),
            https: BTreeMap::new(),
            secrets: BTreeSet::new(),
            releases: BTreeMap::new(),
        }
    }
}

impl Policy {
    pub fn to_grants(&self) -> Vec<Grant> {
        let mut grants = Vec::new();
        for (target, tags) in &self.read {
            grants.push(Grant::AllowRead(
                target.clone(),
                tags.iter().cloned().collect(),
            ));
        }
        for (target, tags) in &self.write {
            grants.push(Grant::AllowWrite(
                target.clone(),
                tags.iter().cloned().collect(),
            ));
        }
        for (target, tags) in &self.export {
            grants.push(Grant::AllowExport(
                target.clone(),
                tags.iter().cloned().collect(),
            ));
        }
        for ((host, path, cred), entry) in &self.https {
            grants.push(Grant::AllowHttps(
                host.clone(),
                path.clone(),
                cred.clone(),
                entry.query_keys.iter().cloned().collect(),
                entry.tags.iter().cloned().collect(),
            ));
        }
        for name in &self.secrets {
            grants.push(Grant::AllowSecret(name.clone()));
        }
        grants
    }
}

pub fn intersect_policies(policies: &[Policy]) -> Policy {
    let Some((first, rest)) = policies.split_first() else {
        return Policy::default();
    };
    let mut acc = first.clone();
    acc.min_group_size = acc.min_group_size.max(5);
    for p in rest {
        acc.min_group_size = acc.min_group_size.max(p.min_group_size).max(5);
        acc.forbid_manual_declassify |= p.forbid_manual_declassify;
        acc.read = intersect_target_map(&acc.read, &p.read);
        acc.write = intersect_target_map(&acc.write, &p.write);
        acc.export = intersect_target_map(&acc.export, &p.export);
        acc.https = acc
            .https
            .iter()
            .filter_map(|(k, v)| {
                p.https.get(k).map(|o| {
                    (
                        k.clone(),
                        HttpsGrant {
                            query_keys: v.query_keys.intersection(&o.query_keys).cloned().collect(),
                            tags: v.tags.intersection(&o.tags).cloned().collect(),
                        },
                    )
                })
            })
            .collect();
        acc.secrets = acc.secrets.intersection(&p.secrets).cloned().collect();
        acc.releases = acc
            .releases
            .iter()
            .filter_map(|(k, v)| {
                let o = p.releases.get(k)?;
                let tags: BTreeSet<String> = v.tags.intersection(&o.tags).cloned().collect();
                if tags.is_empty() && !v.tags.is_empty() && !o.tags.is_empty() {
                    return None;
                }
                Some((
                    k.clone(),
                    ReleaseGrant {
                        coarser: v.coarser.intersection(&o.coarser).cloned().collect(),
                        tags,
                    },
                ))
            })
            .collect();
    }
    acc
}

fn intersect_target_map(
    a: &BTreeMap<Target, BTreeSet<String>>,
    b: &BTreeMap<Target, BTreeSet<String>>,
) -> BTreeMap<Target, BTreeSet<String>> {
    a.iter()
        .filter_map(|(k, v)| {
            b.get(k)
                .map(|o| (k.clone(), v.intersection(o).cloned().collect()))
        })
        .collect()
}

pub fn parse_policy(bytes: &[u8]) -> Result<Policy, HostError> {
    let text = validate_source_utf8(bytes).map_err(|off| {
        HostError::new(
            0,
            format!("invalid UTF-8 or forbidden scalar at byte {off}"),
        )
    })?;
    let mut policy = Policy::default();
    let mut seen_min = false;
    let mut seen_forbid = false;
    for (idx, raw_line) in text.split('\n').enumerate() {
        let line_no = idx + 1;
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        let mut s = Scanner::new(line, line_no);
        s.skip_hspace();
        if s.is_eof() {
            continue;
        }
        let kw = s.read_ident()?;
        match kw {
            "min_group_size" => {
                if seen_min {
                    return Err(HostError::new(
                        line_no,
                        "duplicate min_group_size directive",
                    ));
                }
                seen_min = true;
                need_hspace(&mut s)?;
                let n = s.read_pos_usize()?;
                policy.min_group_size = n.max(5);
            }
            "forbid" => {
                if seen_forbid {
                    return Err(HostError::new(
                        line_no,
                        "duplicate forbid manual_declassify directive",
                    ));
                }
                seen_forbid = true;
                need_hspace(&mut s)?;
                if s.read_ident()? != "manual_declassify" {
                    return Err(HostError::new(
                        line_no,
                        "expected manual_declassify after forbid",
                    ));
                }
                policy.forbid_manual_declassify = true;
            }
            "allow" => parse_allow(&mut s, &mut policy)?,
            _ => {
                return Err(HostError::new(
                    line_no,
                    format!("unknown policy directive '{kw}'"),
                ));
            }
        }
        s.skip_hspace();
        if !s.is_eof() {
            return Err(HostError::new(
                line_no,
                "unexpected trailing tokens on line",
            ));
        }
    }
    Ok(policy)
}

fn need_hspace(s: &mut Scanner<'_>) -> Result<(), HostError> {
    let before = s.pos;
    s.skip_hspace();
    if s.pos == before {
        Err(HostError::new(s.line, "expected whitespace"))
    } else {
        Ok(())
    }
}

fn parse_allow(s: &mut Scanner<'_>, policy: &mut Policy) -> Result<(), HostError> {
    need_hspace(s)?;
    let action = s.read_ident()?;
    need_hspace(s)?;
    match action {
        "read" | "write" | "export" => {
            let target = parse_target(s)?;
            need_hspace(s)?;
            let tags = parse_tag_list(s)?;
            let map = match action {
                "read" => &mut policy.read,
                "write" => &mut policy.write,
                _ => &mut policy.export,
            };
            if map.contains_key(&target) {
                return Err(HostError::new(
                    s.line,
                    format!("duplicate allow {action} directive for target"),
                ));
            }
            map.insert(target, tags);
        }
        "https" => {
            let host = s.read_string()?;
            if !is_valid_https_host(&host) {
                return Err(HostError::new(s.line, "invalid https host in policy"));
            }
            need_hspace(s)?;
            let path = s.read_string()?;
            if !is_valid_https_path(&path) {
                return Err(HostError::new(s.line, "invalid https path in policy"));
            }
            need_hspace(s)?;
            let cred = if s.peek_byte() == Some(b'"') {
                let c = s.read_string()?;
                if !has_no_controls(&c) {
                    return Err(HostError::new(s.line, "invalid credential name in policy"));
                }
                Some(c)
            } else if s.read_ident()? == "none" {
                None
            } else {
                return Err(HostError::new(
                    s.line,
                    "expected 'none' or credential string",
                ));
            };
            need_hspace(s)?;
            let mut query_keys = BTreeSet::new();
            if s.peek_byte() != Some(b'[') {
                if s.read_ident()? != "query_keys" {
                    return Err(HostError::new(
                        s.line,
                        "expected 'query_keys' or tag list in allow https",
                    ));
                }
                need_hspace(s)?;
                query_keys = parse_string_list(s, true)?;
                need_hspace(s)?;
            }
            let tags = parse_tag_list(s)?;
            let key = (host, path, cred);
            if policy.https.contains_key(&key) {
                return Err(HostError::new(s.line, "duplicate allow https directive"));
            }
            policy.https.insert(key, HttpsGrant { query_keys, tags });
        }
        "release" => {
            let digest = s.read_string()?;
            if !is_valid_digest_hex(&digest) {
                return Err(HostError::new(
                    s.line,
                    "release digest must be 64 lowercase hex digits",
                ));
            }
            need_hspace(s)?;
            let reason = s.read_string()?;
            if !has_no_controls(&reason) || reason.trim().is_empty() {
                return Err(HostError::new(
                    s.line,
                    "release reason cannot be blank or contain control characters",
                ));
            }
            need_hspace(s)?;
            let mut coarser = BTreeSet::new();
            if s.peek_byte() != Some(b'[') {
                if s.read_ident()? != "coarser" {
                    return Err(HostError::new(
                        s.line,
                        "expected 'coarser' or tag list in allow release",
                    ));
                }
                need_hspace(s)?;
                coarser = parse_ident_list(s, false)?;
                need_hspace(s)?;
            }
            let tags = parse_tag_list(s)?;
            let key = (digest, reason);
            if policy.releases.contains_key(&key) {
                return Err(HostError::new(
                    s.line,
                    "duplicate allow release directive for digest and reason",
                ));
            }
            policy.releases.insert(key, ReleaseGrant { coarser, tags });
        }
        "secret" => {
            let name = s.read_string()?;
            if !has_no_controls(&name) {
                return Err(HostError::new(s.line, "invalid secret name in policy"));
            }
            if !policy.secrets.insert(name) {
                return Err(HostError::new(s.line, "duplicate allow secret directive"));
            }
        }
        _ => {
            return Err(HostError::new(
                s.line,
                format!("unknown allow action '{action}'"),
            ));
        }
    }
    Ok(())
}

fn parse_target(s: &mut Scanner<'_>) -> Result<Target, HostError> {
    let kind = s.read_ident()?;
    need_hspace(s)?;
    match kind {
        "file" => {
            let path = s.read_string()?;
            if !is_supported_file_path(&path) {
                return Err(HostError::new(
                    s.line,
                    "invalid or unsupported relative file path in policy",
                ));
            }
            Ok(Target::File(path))
        }
        "db" => {
            let conn = s.read_ident()?.to_owned();
            if !is_ident(&conn) {
                return Err(HostError::new(s.line, "invalid connection name"));
            }
            need_hspace(s)?;
            let table = s.read_string()?;
            if !has_no_controls(&table) {
                return Err(HostError::new(s.line, "invalid table name in policy"));
            }
            Ok(Target::Db(conn, table))
        }
        _ => Err(HostError::new(
            s.line,
            format!("expected 'file' or 'db' target, got '{kind}'"),
        )),
    }
}

fn parse_tag_list(s: &mut Scanner<'_>) -> Result<BTreeSet<String>, HostError> {
    let items = parse_ident_list(s, true)?;
    for t in &items {
        if t == "untrusted" {
            return Err(HostError::new(
                s.line,
                "'untrusted' is not permitted in policy tag list",
            ));
        }
    }
    Ok(items)
}

fn parse_ident_list(s: &mut Scanner<'_>, allow_empty: bool) -> Result<BTreeSet<String>, HostError> {
    parse_bracket_list(s, allow_empty, |sc| Ok(sc.read_ident()?.to_owned()))
}

fn parse_string_list(
    s: &mut Scanner<'_>,
    allow_empty: bool,
) -> Result<BTreeSet<String>, HostError> {
    parse_bracket_list(s, allow_empty, |sc| {
        let v = sc.read_string()?;
        if !has_no_controls(&v) {
            return Err(HostError::new(
                sc.line,
                "invalid string item in policy list",
            ));
        }
        Ok(v)
    })
}

fn parse_bracket_list<F>(
    s: &mut Scanner<'_>,
    allow_empty: bool,
    mut elem: F,
) -> Result<BTreeSet<String>, HostError>
where
    F: FnMut(&mut Scanner<'_>) -> Result<String, HostError>,
{
    s.expect_byte(b'[')?;
    s.skip_hspace();
    let mut set = BTreeSet::new();
    if s.eat_byte(b']') {
        if !allow_empty {
            return Err(HostError::new(s.line, "expected non-empty list"));
        }
        return Ok(set);
    }
    loop {
        s.skip_hspace();
        let item = elem(s)?;
        if !set.insert(item) {
            return Err(HostError::new(s.line, "duplicate item in policy list"));
        }
        s.skip_hspace();
        if s.eat_byte(b',') {
            continue;
        }
        if s.eat_byte(b']') {
            return Ok(set);
        }
        return Err(HostError::new(s.line, "expected ',' or ']' in policy list"));
    }
}
