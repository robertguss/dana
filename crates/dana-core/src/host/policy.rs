#![forbid(unsafe_code)]
use super::{
    HostError, Scanner, has_no_controls, is_ident, is_supported_file_pattern, is_valid_digest_hex,
    match_single_segment_pattern, validate_source_utf8,
};
use crate::ir::{Adapter, Destination, Grant, Program, Target, quote};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ReleaseTarget {
    SinkPlan { sink: String, plan: usize },
    UnattachedPlan(usize),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ReleaseKey {
    pub digest: String,
    pub target: ReleaseTarget,
    pub reason: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseGrant {
    pub coarser: BTreeSet<String>,
    pub tags: BTreeSet<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum BudgetTarget {
    Target(Target),
    Stdout,
}

impl BudgetTarget {
    #[must_use]
    pub fn canonical_key(&self) -> String {
        match self {
            Self::Target(Target::File(path)) => format!("file:{}", quote(path)),
            Self::Target(Target::Db(conn, table)) => {
                format!("db:{}:{}", quote(conn), quote(table))
            }
            Self::Stdout => "stdout".to_owned(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct FilePolicyLayer {
    pub read: BTreeMap<Target, BTreeSet<String>>,
    pub write: BTreeMap<Target, BTreeSet<String>>,
    pub export: BTreeMap<Target, BTreeSet<String>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Policy {
    pub min_group_size: usize,
    pub forbid_manual_declassify: bool,
    pub read: BTreeMap<Target, BTreeSet<String>>,
    pub write: BTreeMap<Target, BTreeSet<String>>,
    pub export: BTreeMap<Target, BTreeSet<String>>,
    pub file_layers: Vec<FilePolicyLayer>,
    pub secrets: BTreeSet<String>,
    pub releases: BTreeMap<ReleaseKey, ReleaseGrant>,
    pub release_budgets: BTreeMap<BudgetTarget, usize>,
}

impl Default for Policy {
    fn default() -> Self {
        Self {
            min_group_size: 5,
            forbid_manual_declassify: false,
            read: BTreeMap::new(),
            write: BTreeMap::new(),
            export: BTreeMap::new(),
            file_layers: Vec::new(),
            secrets: BTreeSet::new(),
            releases: BTreeMap::new(),
            release_budgets: BTreeMap::new(),
        }
    }
}

impl Policy {
    pub fn resolve_file_target<'a>(
        map: &'a BTreeMap<Target, BTreeSet<String>>,
        path: &str,
    ) -> Result<Option<&'a BTreeSet<String>>, String> {
        if let Some(exact) = map.get(&Target::File(path.to_owned())) {
            return Ok(Some(exact));
        }
        let mut matched: Vec<(&str, &'a BTreeSet<String>)> = Vec::new();
        for (target, tags) in map {
            if let Target::File(pat) = target
                && pat.contains('*')
                && match_single_segment_pattern(pat, path)
            {
                matched.push((pat.as_str(), tags));
            }
        }
        match matched.len() {
            0 => Ok(None),
            1 => Ok(Some(matched[0].1)),
            _ => Err(format!(
                "ambiguous wildcard policy match for file \"{path}\""
            )),
        }
    }

    fn resolve_file_action(
        &self,
        pick: impl Fn(&FilePolicyLayer) -> &BTreeMap<Target, BTreeSet<String>>,
        direct: &BTreeMap<Target, BTreeSet<String>>,
        path: &str,
    ) -> Result<Option<BTreeSet<String>>, String> {
        if self.file_layers.is_empty() {
            return Self::resolve_file_target(direct, path).map(|o| o.cloned());
        }
        let mut acc: Option<BTreeSet<String>> = None;
        let mut denied = false;
        for layer in &self.file_layers {
            let resolved = Self::resolve_file_target(pick(layer), path)?;
            match resolved {
                Some(tags) if !denied => {
                    acc = Some(match acc {
                        None => tags.clone(),
                        Some(cur) => cur.intersection(tags).cloned().collect(),
                    });
                }
                Some(_) => {}
                None => {
                    denied = true;
                    acc = None;
                }
            }
        }
        Ok(if denied { None } else { acc })
    }

    pub fn resolve_read_tags(&self, target: &Target) -> Result<Option<BTreeSet<String>>, String> {
        match target {
            Target::Db(..) => Ok(self.read.get(target).cloned()),
            Target::File(path) => self.resolve_file_action(|l| &l.read, &self.read, path),
        }
    }

    pub fn resolve_write_tags(&self, target: &Target) -> Result<Option<BTreeSet<String>>, String> {
        match target {
            Target::Db(..) => Ok(self.write.get(target).cloned()),
            Target::File(path) => self.resolve_file_action(|l| &l.write, &self.write, path),
        }
    }

    pub fn resolve_export_tags(&self, target: &Target) -> Result<Option<BTreeSet<String>>, String> {
        match target {
            Target::Db(..) => Ok(self.export.get(target).cloned()),
            Target::File(path) => self.resolve_file_action(|l| &l.export, &self.export, path),
        }
    }

    pub fn matching_release_budgets(&self, concrete: &BudgetTarget) -> Vec<(&BudgetTarget, usize)> {
        let mut out = Vec::new();
        for (bt, &limit) in &self.release_budgets {
            let matches = match (bt, concrete) {
                (
                    BudgetTarget::Target(Target::File(pat)),
                    BudgetTarget::Target(Target::File(p)),
                ) if pat.contains('*') => match_single_segment_pattern(pat, p),
                _ => bt == concrete,
            };
            if matches {
                out.push((bt, limit));
            }
        }
        out
    }

    pub fn to_grants(&self) -> Vec<Grant> {
        let mut grants = Vec::new();
        for (target, tags) in &self.read {
            if matches!(target, Target::File(p) if p.contains('*')) {
                continue;
            }
            grants.push(Grant::AllowRead(
                target.clone(),
                tags.iter().cloned().collect(),
            ));
        }
        for (target, tags) in &self.write {
            if matches!(target, Target::File(p) if p.contains('*')) {
                continue;
            }
            grants.push(Grant::AllowWrite(
                target.clone(),
                tags.iter().cloned().collect(),
            ));
        }
        for (target, tags) in &self.export {
            if matches!(target, Target::File(p) if p.contains('*')) {
                continue;
            }
            grants.push(Grant::AllowExport(
                target.clone(),
                tags.iter().cloned().collect(),
            ));
        }
        for name in &self.secrets {
            grants.push(Grant::AllowSecret(name.clone()));
        }
        grants
    }

    pub fn to_grants_for_program(&self, program: &Program) -> Result<Vec<Grant>, String> {
        let mut read = BTreeMap::new();
        let mut write = BTreeMap::new();
        let mut export = BTreeMap::new();
        for (t, tags) in &self.read {
            match t {
                Target::Db(..) => {
                    read.insert(t.clone(), tags.clone());
                }
                Target::File(p) if !p.contains('*') => {
                    if let Some(resolved) = self.resolve_read_tags(t)? {
                        read.insert(t.clone(), resolved);
                    }
                }
                Target::File(_) => {}
            }
        }
        for (t, tags) in &self.write {
            match t {
                Target::Db(..) => {
                    write.insert(t.clone(), tags.clone());
                }
                Target::File(p) if !p.contains('*') => {
                    if let Some(resolved) = self.resolve_write_tags(t)? {
                        write.insert(t.clone(), resolved);
                    }
                }
                Target::File(_) => {}
            }
        }
        for (t, tags) in &self.export {
            match t {
                Target::Db(..) => {
                    export.insert(t.clone(), tags.clone());
                }
                Target::File(p) if !p.contains('*') => {
                    if let Some(resolved) = self.resolve_export_tags(t)? {
                        export.insert(t.clone(), resolved);
                    }
                }
                Target::File(_) => {}
            }
        }
        for src in &program.sources {
            if let Adapter::File(path, _) = &src.ty.0 {
                let target = Target::File(path.clone());
                if let Some(tags) = self.resolve_read_tags(&target)? {
                    read.insert(target, tags);
                }
            }
        }
        for sink in &program.sinks {
            if let Destination::File(path, ..) = &sink.ty.0 {
                let target = Target::File(path.clone());
                if let Some(tags) = self.resolve_write_tags(&target)? {
                    write.insert(target.clone(), tags);
                }
                if let Some(tags) = self.resolve_export_tags(&target)? {
                    export.insert(target, tags);
                }
            }
        }
        let mut grants = Vec::new();
        for (target, tags) in read {
            grants.push(Grant::AllowRead(target, tags.into_iter().collect()));
        }
        for (target, tags) in write {
            grants.push(Grant::AllowWrite(target, tags.into_iter().collect()));
        }
        for (target, tags) in export {
            grants.push(Grant::AllowExport(target, tags.into_iter().collect()));
        }
        for name in &self.secrets {
            grants.push(Grant::AllowSecret(name.clone()));
        }
        Ok(grants)
    }
}

fn map_has_file_wildcard(map: &BTreeMap<Target, BTreeSet<String>>) -> bool {
    map.keys()
        .any(|k| matches!(k, Target::File(p) if p.contains('*')))
}

fn policy_has_file_wildcard(p: &Policy) -> bool {
    !p.file_layers.is_empty()
        || map_has_file_wildcard(&p.read)
        || map_has_file_wildcard(&p.write)
        || map_has_file_wildcard(&p.export)
}

fn file_only_entries(
    map: &BTreeMap<Target, BTreeSet<String>>,
) -> BTreeMap<Target, BTreeSet<String>> {
    map.iter()
        .filter(|(k, _)| matches!(k, Target::File(_)))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect()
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
        for (target, &limit) in &p.release_budgets {
            acc.release_budgets
                .entry(target.clone())
                .and_modify(|cur| *cur = (*cur).min(limit))
                .or_insert(limit);
        }
    }
    if policies.len() > 1 && policies.iter().any(policy_has_file_wildcard) {
        let mut layers = Vec::new();
        for p in policies {
            if !p.file_layers.is_empty() {
                layers.extend(p.file_layers.iter().cloned());
            } else {
                layers.push(FilePolicyLayer {
                    read: file_only_entries(&p.read),
                    write: file_only_entries(&p.write),
                    export: file_only_entries(&p.export),
                });
            }
        }
        layers.sort();
        layers.dedup();
        acc.file_layers = layers;
    }
    acc
}

fn intersect_target_map(
    a: &BTreeMap<Target, BTreeSet<String>>,
    b: &BTreeMap<Target, BTreeSet<String>>,
) -> BTreeMap<Target, BTreeSet<String>> {
    let mut out = BTreeMap::new();
    for (k, v) in a {
        match k {
            Target::Db(..) => {
                if let Some(o) = b.get(k) {
                    out.insert(k.clone(), v.intersection(o).cloned().collect());
                }
            }
            Target::File(p) if p.contains('*') => {
                if let Some(o) = b.get(k) {
                    out.insert(k.clone(), v.intersection(o).cloned().collect());
                }
            }
            Target::File(p) => {
                if let Ok(Some(o)) = Policy::resolve_file_target(b, p) {
                    out.insert(k.clone(), v.intersection(o).cloned().collect());
                }
            }
        }
    }
    for (k, o) in b {
        if let Target::File(p) = k
            && !p.contains('*')
            && !out.contains_key(k)
            && let Ok(Some(v)) = Policy::resolve_file_target(a, p)
        {
            out.insert(k.clone(), v.intersection(o).cloned().collect());
        }
    }
    out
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
            "release_budget" => parse_release_budget(&mut s, &mut policy)?,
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
        "release" => {
            let digest = s.read_string()?;
            if !is_valid_digest_hex(&digest) {
                return Err(HostError::new(
                    s.line,
                    "release digest must be 64 lowercase hex digits",
                ));
            }
            need_hspace(s)?;
            let target = parse_release_target(s)?;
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
            let key = ReleaseKey {
                digest,
                target,
                reason,
            };
            if policy.releases.contains_key(&key) {
                return Err(HostError::new(
                    s.line,
                    "duplicate allow release directive for digest, target, and reason",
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

fn parse_release_target(s: &mut Scanner<'_>) -> Result<ReleaseTarget, HostError> {
    let kw = s.read_ident()?;
    need_hspace(s)?;
    match kw {
        "sink" => {
            let sink = s.read_ident()?.to_owned();
            if !is_ident(&sink) {
                return Err(HostError::new(s.line, "invalid sink name in allow release"));
            }
            need_hspace(s)?;
            if s.read_ident()? != "plan" {
                return Err(HostError::new(
                    s.line,
                    "expected 'plan' after sink name in allow release",
                ));
            }
            need_hspace(s)?;
            let plan = s.read_nonneg_usize()?;
            Ok(ReleaseTarget::SinkPlan { sink, plan })
        }
        "plan" => {
            let plan = s.read_nonneg_usize()?;
            Ok(ReleaseTarget::UnattachedPlan(plan))
        }
        _ => Err(HostError::new(
            s.line,
            format!("expected 'sink' or 'plan' target in allow release, got '{kw}'"),
        )),
    }
}

fn parse_release_budget(s: &mut Scanner<'_>, policy: &mut Policy) -> Result<(), HostError> {
    need_hspace(s)?;
    let kind = s.read_ident()?;
    let target = if kind == "stdout" {
        BudgetTarget::Stdout
    } else {
        need_hspace(s)?;
        BudgetTarget::Target(parse_target_kind(s, kind)?)
    };
    need_hspace(s)?;
    let max_runs = s.read_pos_usize()?;
    if policy.release_budgets.contains_key(&target) {
        return Err(HostError::new(
            s.line,
            "duplicate release_budget directive for target",
        ));
    }
    policy.release_budgets.insert(target, max_runs);
    Ok(())
}

fn parse_target(s: &mut Scanner<'_>) -> Result<Target, HostError> {
    let kind = s.read_ident()?;
    need_hspace(s)?;
    parse_target_kind(s, kind)
}

fn parse_target_kind(s: &mut Scanner<'_>, kind: &str) -> Result<Target, HostError> {
    match kind {
        "file" => {
            let path = s.read_string()?;
            if !is_supported_file_pattern(&path) {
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
