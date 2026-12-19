#![forbid(unsafe_code)]

use crate::formats::fs_safe::{FileIdentity, HostFs, host_file_identity};
use dana_core::frontend::{
    Diagnostic, FileId, SourceBundle, SourceMap, Span,
    ast::Decl,
    imports::{MAX_IMPORT_FILES, is_valid_import_path},
    lexer, parser,
};
use dana_core::host::{is_forbidden_scalar, sanitize_display};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};

pub const MAX_WORKSPACE_FILE_BYTES: usize = 4 * 1024 * 1024;
pub const MAX_WORKSPACE_BUNDLE_BYTES: usize = 12 * 1024 * 1024;

#[derive(Clone, Copy, PartialEq, Eq)]
enum VisitState {
    Visiting,
    Visited,
}

enum LoadStep {
    Enter { raw_path: String, span: Span },
    Exit { canon: String },
}

struct LoaderCtx<'a> {
    workspace_fs: &'a HostFs,
    forbidden_file_ids: &'a BTreeSet<FileIdentity>,
    host_file_paths: &'a [PathBuf],
    reject_hardlinks: bool,
    redact_io_errors: bool,
    include_excerpts: bool,
}

fn render_loader_diag(diag: Diagnostic, sources: &SourceMap, include_excerpts: bool) -> String {
    if include_excerpts {
        diag.render_in(sources)
    } else {
        diag.render_in_without_excerpt(sources)
    }
}

pub fn load_entry_workspace(entry_path: &Path) -> Result<SourceBundle, String> {
    load_entry_workspace_opts(entry_path, true)
}

pub fn load_entry_workspace_no_excerpts(entry_path: &Path) -> Result<SourceBundle, String> {
    load_entry_workspace_opts(entry_path, false)
}

fn load_entry_workspace_opts(
    entry_path: &Path,
    include_excerpts: bool,
) -> Result<SourceBundle, String> {
    let scrub =
        |s: String| dana_core::firewall::FirewallRules::<Vec<u8>>::default().scrub_error(&s);
    let entry_file = fs::File::open(entry_path)
        .map_err(|e| scrub(format!("failed to read file {}: {e}", entry_path.display())))?;
    let entry_id = file_handle_identity(&entry_file);
    let entry_bytes = read_bounded(entry_file, MAX_WORKSPACE_FILE_BYTES, "entry .dana file")
        .map_err(|e| scrub(format!("{}: {e}", entry_path.display())))?;
    let entry_name = entry_path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("main.dana")
        .to_owned();

    let (mut sources, imports) = parse_file_imports(Some(entry_name.clone()), &entry_bytes);
    if imports.is_empty() {
        return Ok(SourceBundle::single(entry_name, entry_bytes));
    }

    let parent = match entry_path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let workspace_fs = HostFs::new(parent)
        .map_err(|e| sanitize_display(&format!("failed to open workspace directory: {e}")))?;
    let empty_forbidden = BTreeSet::new();
    let ctx = LoaderCtx {
        workspace_fs: &workspace_fs,
        forbidden_file_ids: &empty_forbidden,
        host_file_paths: &[],
        reject_hardlinks: false,
        redact_io_errors: false,
        include_excerpts,
    };
    load_transitive_imports(
        &ctx,
        entry_name,
        entry_bytes,
        entry_id,
        imports,
        &mut sources,
    )
}

pub fn load_mcp_workspace(
    workspace_fs: &HostFs,
    entry_rel: &str,
    forbidden_file_ids: &BTreeSet<FileIdentity>,
    host_file_paths: &[PathBuf],
) -> Result<(PathBuf, SourceBundle), String> {
    load_mcp_workspace_opts(
        workspace_fs,
        entry_rel,
        forbidden_file_ids,
        host_file_paths,
        true,
    )
}

pub fn load_mcp_workspace_opts(
    workspace_fs: &HostFs,
    entry_rel: &str,
    forbidden_file_ids: &BTreeSet<FileIdentity>,
    host_file_paths: &[PathBuf],
    include_excerpts: bool,
) -> Result<(PathBuf, SourceBundle), String> {
    if !is_valid_import_path(entry_rel) {
        return Err("file path must be a safe relative .dana path within workspace".into());
    }
    let (file, resolved_path, entry_id) = workspace_fs.open_read(entry_rel).map_err(|_| {
        "workspace file missing, outside workspace, or forbidden symlink".to_owned()
    })?;
    if is_forbidden_host_id(entry_id, forbidden_file_ids, host_file_paths) {
        return Err("workspace file aliases a host-protected file".into());
    }
    if has_multiple_hardlinks(&file) {
        return Err("workspace file hardlinks are forbidden".into());
    }
    let entry_bytes = read_bounded(file, MAX_WORKSPACE_FILE_BYTES, "workspace .dana file")?;
    let entry_name = entry_rel.to_owned();
    let (mut sources, imports) = parse_file_imports(Some(entry_name.clone()), &entry_bytes);
    if imports.is_empty() {
        return Ok((resolved_path, SourceBundle::single(entry_name, entry_bytes)));
    }
    let ctx = LoaderCtx {
        workspace_fs,
        forbidden_file_ids,
        host_file_paths,
        reject_hardlinks: true,
        redact_io_errors: true,
        include_excerpts,
    };
    let bundle = load_transitive_imports(
        &ctx,
        entry_name,
        entry_bytes,
        Some(entry_id),
        imports,
        &mut sources,
    )?;
    Ok((resolved_path, bundle))
}

pub(crate) fn is_forbidden_host_id(
    id: FileIdentity,
    startup_ids: &BTreeSet<FileIdentity>,
    host_file_paths: &[PathBuf],
) -> bool {
    if startup_ids.contains(&id) {
        return true;
    }
    for p in host_file_paths {
        if host_file_identity(p) == Some(id) {
            return true;
        }
        if let Ok(canon) = fs::canonicalize(p)
            && host_file_identity(&canon) == Some(id)
        {
            return true;
        }
    }
    false
}

#[cfg(unix)]
pub(crate) fn has_multiple_hardlinks(file: &fs::File) -> bool {
    use std::os::unix::fs::MetadataExt;
    file.metadata().map_or(true, |meta| meta.nlink() > 1)
}

#[cfg(not(unix))]
pub(crate) fn has_multiple_hardlinks(_file: &fs::File) -> bool {
    false
}

struct ImportGraphState {
    total_bytes: usize,
    files: Vec<(String, Vec<u8>)>,
    aliases: BTreeMap<String, String>,
    inode_to_canon: BTreeMap<FileIdentity, String>,
    states: BTreeMap<String, VisitState>,
    stack: Vec<LoadStep>,
}

fn loader_err(
    span: Span,
    msg: impl Into<String>,
    sources: &SourceMap,
    ctx: &LoaderCtx<'_>,
) -> String {
    render_loader_diag(
        Diagnostic::new("E0101", Some(span), msg.into()),
        sources,
        ctx.include_excerpts,
    )
}

fn load_transitive_imports(
    ctx: &LoaderCtx<'_>,
    entry_name: String,
    entry_bytes: Vec<u8>,
    entry_id: Option<FileIdentity>,
    entry_imports: Vec<(String, Span)>,
    sources: &mut SourceMap,
) -> Result<SourceBundle, String> {
    let mut state = ImportGraphState {
        total_bytes: entry_bytes.len(),
        files: vec![(entry_name.clone(), entry_bytes)],
        aliases: BTreeMap::new(),
        inode_to_canon: BTreeMap::new(),
        states: BTreeMap::new(),
        stack: Vec::with_capacity(entry_imports.len() + 1),
    };
    if let Some(id) = entry_id {
        state.inode_to_canon.insert(id, entry_name.clone());
    }
    state
        .states
        .insert(entry_name.clone(), VisitState::Visiting);
    state.stack.push(LoadStep::Exit {
        canon: entry_name.clone(),
    });
    for (raw_path, span) in entry_imports.into_iter().rev() {
        state.stack.push(LoadStep::Enter { raw_path, span });
    }

    while let Some(step) = state.stack.pop() {
        match step {
            LoadStep::Exit { canon } => {
                state.states.insert(canon, VisitState::Visited);
            }
            LoadStep::Enter { raw_path, span } => {
                enter_import_node(ctx, &mut state, raw_path, span, sources)?;
            }
        }
    }

    Ok(SourceBundle::multi(entry_name, state.files, state.aliases))
}

fn check_visit_state(
    states: &BTreeMap<String, VisitState>,
    canon: &str,
    raw_path: &str,
    span: Span,
    sources: &SourceMap,
    ctx: &LoaderCtx<'_>,
) -> Result<bool, String> {
    match states.get(canon) {
        Some(VisitState::Visited) => Ok(true),
        Some(VisitState::Visiting) => Err(loader_err(
            span,
            format!("import cycle involving '{raw_path}'"),
            sources,
            ctx,
        )),
        None => Ok(false),
    }
}

fn open_validated_import(
    ctx: &LoaderCtx<'_>,
    raw_path: &str,
    span: Span,
    sources: &SourceMap,
) -> Result<(fs::File, FileIdentity), String> {
    let (file, _, id) = ctx.workspace_fs.open_read(raw_path).map_err(|_| {
        let msg = if ctx.redact_io_errors {
            "imported workspace file missing, outside workspace, or forbidden symlink".to_owned()
        } else {
            format!(
                "cannot import '{raw_path}': file missing, symlink forbidden, or outside workspace"
            )
        };
        loader_err(span, msg, sources, ctx)
    })?;
    if is_forbidden_host_id(id, ctx.forbidden_file_ids, ctx.host_file_paths) {
        return Err(loader_err(
            span,
            "imported workspace file aliases a host-protected file",
            sources,
            ctx,
        ));
    }
    if ctx.reject_hardlinks && has_multiple_hardlinks(&file) {
        return Err(loader_err(
            span,
            "imported workspace file hardlinks are forbidden",
            sources,
            ctx,
        ));
    }
    Ok((file, id))
}

fn enter_import_node(
    ctx: &LoaderCtx<'_>,
    state: &mut ImportGraphState,
    raw_path: String,
    span: Span,
    sources: &mut SourceMap,
) -> Result<(), String> {
    if !is_valid_import_path(&raw_path) {
        return Err(loader_err(
            span,
            format!("invalid import path '{raw_path}'; expected safe relative '.dana' path"),
            sources,
            ctx,
        ));
    }
    if let Some(canon) = state
        .states
        .contains_key(&raw_path)
        .then_some(raw_path.as_str())
        .or_else(|| state.aliases.get(&raw_path).map(String::as_str))
        && check_visit_state(&state.states, canon, &raw_path, span, sources, ctx)?
    {
        return Ok(());
    }
    let (file, id) = open_validated_import(ctx, &raw_path, span, sources)?;
    if let Some(canon) = state.inode_to_canon.get(&id).cloned() {
        if canon != raw_path {
            state.aliases.insert(raw_path.clone(), canon.clone());
        }
        if check_visit_state(&state.states, &canon, &raw_path, span, sources, ctx)? {
            return Ok(());
        }
    }
    if state.files.len() >= MAX_IMPORT_FILES {
        return Err(loader_err(
            span,
            format!("program exceeds maximum imported file limit ({MAX_IMPORT_FILES})"),
            sources,
            ctx,
        ));
    }
    let bytes = read_bounded(file, MAX_WORKSPACE_FILE_BYTES, "imported .dana file")
        .map_err(|msg| loader_err(span, msg, sources, ctx))?;
    state.total_bytes = state
        .total_bytes
        .checked_add(bytes.len())
        .filter(|&n| n <= MAX_WORKSPACE_BUNDLE_BYTES)
        .ok_or_else(|| {
            loader_err(
                span,
                "imported workspace files exceed combined size limit",
                sources,
                ctx,
            )
        })?;
    if state.states.contains_key(&raw_path) {
        return Err(loader_err(
            span,
            format!("import file '{raw_path}' changed inode during load"),
            sources,
            ctx,
        ));
    }
    state.inode_to_canon.insert(id, raw_path.clone());
    state.states.insert(raw_path.clone(), VisitState::Visiting);
    let child_imports = register_and_extract_imports(sources, Some(raw_path.clone()), &bytes);
    state.files.push((raw_path.clone(), bytes));
    state.stack.push(LoadStep::Exit { canon: raw_path });
    for (child_path, child_span) in child_imports.into_iter().rev() {
        state.stack.push(LoadStep::Enter {
            raw_path: child_path,
            span: child_span,
        });
    }
    Ok(())
}

#[cfg(unix)]
fn file_handle_identity(file: &fs::File) -> Option<FileIdentity> {
    use std::os::unix::fs::MetadataExt;
    let meta = file.metadata().ok()?;
    meta.is_file().then(|| FileIdentity {
        dev: meta.dev(),
        ino: meta.ino(),
    })
}

#[cfg(not(unix))]
fn file_handle_identity(file: &fs::File) -> Option<FileIdentity> {
    let meta = file.metadata().ok()?;
    meta.is_file().then_some(FileIdentity { dev: 0, ino: 0 })
}

fn read_bounded(file: fs::File, limit: usize, label: &str) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    let cap = (limit + 1) as u64;
    file.take(cap)
        .read_to_end(&mut bytes)
        .map_err(|_| format!("failed to read {label}"))?;
    if bytes.len() > limit {
        return Err(format!("{label} exceeds 4 MiB limit"));
    }
    Ok(bytes)
}

fn parse_file_imports(name: Option<String>, bytes: &[u8]) -> (SourceMap, Vec<(String, Span)>) {
    let mut sources = SourceMap::new();
    let imports = register_and_extract_imports(&mut sources, name, bytes);
    (sources, imports)
}

fn register_and_extract_imports(
    sources: &mut SourceMap,
    name: Option<String>,
    bytes: &[u8],
) -> Vec<(String, Span)> {
    let Ok(text) = std::str::from_utf8(bytes) else {
        return Vec::new();
    };
    let file_id: FileId = sources.add(name, text.to_owned());
    if text.chars().any(is_forbidden_scalar) {
        return Vec::new();
    }
    let Ok(tokens) = lexer::lex_with_file(file_id, text) else {
        return Vec::new();
    };
    let Ok(prog) = parser::parse(tokens) else {
        return Vec::new();
    };
    prog.decls
        .into_iter()
        .filter_map(|d| match d {
            Decl::Import(imp) => Some((imp.path, imp.path_span)),
            _ => None,
        })
        .collect()
}
