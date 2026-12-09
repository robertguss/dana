#![forbid(unsafe_code)]
use super::{
    Diagnostic, FileId, SourceBundle, SourceMap, Span,
    ast::{Decl, Program},
    lexer, parser,
};
use crate::host::{is_forbidden_scalar, is_valid_rel_path};
use std::collections::BTreeMap;

pub const MAX_IMPORT_FILES: usize = 64;

pub fn is_valid_import_path(path: &str) -> bool {
    if !is_valid_rel_path(path) {
        return false;
    }
    let leaf = path.rsplit('/').next().unwrap_or(path);
    leaf.strip_suffix(".dana")
        .is_some_and(|stem| !stem.is_empty())
}

pub fn load_and_merge_bundle(bundle: &SourceBundle) -> (SourceMap, Result<Program, Diagnostic>) {
    let mut sources = SourceMap::new();
    let res = merge_inner(bundle, &mut sources);
    (sources, res)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum VisitState {
    Visiting,
    Visited,
}

enum MergeStep {
    Enter {
        raw_path: String,
        is_entry: bool,
        import_span: Option<Span>,
    },
    Exit {
        canon: String,
    },
}

fn decode_and_register(
    sources: &mut SourceMap,
    name: Option<String>,
    bytes: &[u8],
) -> Result<(FileId, usize), Diagnostic> {
    let text = match std::str::from_utf8(bytes) {
        Ok(s) => s,
        Err(err) => {
            let off = err.valid_up_to();
            let id = sources.add(name, String::new());
            return Err(Diagnostic::new(
                "E0001",
                Some(Span::in_file(id, off, off)),
                format!("invalid UTF-8 or forbidden Unicode scalar at byte {off}"),
            ));
        }
    };
    let id = sources.add(name, text.to_owned());
    for (idx, ch) in text.char_indices() {
        if is_forbidden_scalar(ch) {
            return Err(Diagnostic::new(
                "E0001",
                Some(Span::in_file(id, idx, idx)),
                format!("invalid UTF-8 or forbidden Unicode scalar at byte {idx}"),
            ));
        }
    }
    Ok((id, text.len()))
}

fn check_imported_module_auditability(canon: &str, prog: &Program) -> Result<(), Diagnostic> {
    for decl in &prog.decls {
        match decl {
            Decl::Source(s) => {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(s.span),
                    format!(
                        "imported module '{canon}' cannot declare source '{}'; sources, sinks, and tests must live in the entry file",
                        s.name.name
                    ),
                ));
            }
            Decl::Sink(s) => {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(s.span),
                    format!(
                        "imported module '{canon}' cannot declare sink '{}'; sources, sinks, and tests must live in the entry file",
                        s.name.name
                    ),
                ));
            }
            Decl::Test(t) => {
                return Err(Diagnostic::new(
                    "E0101",
                    Some(t.span),
                    format!(
                        "imported module '{canon}' cannot declare test '{}'; sources, sinks, and tests must live in the entry file",
                        t.title
                    ),
                ));
            }
            Decl::Import(_)
            | Decl::Tag(..)
            | Decl::Schema(_)
            | Decl::Fn(_)
            | Decl::Pipeline(_)
            | Decl::Param(_) => (),
        }
    }
    Ok(())
}

fn merge_inner(bundle: &SourceBundle, sources: &mut SourceMap) -> Result<Program, Diagnostic> {
    let mut states: BTreeMap<String, VisitState> = BTreeMap::new();
    let mut parsed: BTreeMap<String, Program> = BTreeMap::new();
    let mut merged_decls: Vec<Decl> = Vec::new();
    let mut stack = vec![MergeStep::Enter {
        raw_path: bundle.entry.clone(),
        is_entry: true,
        import_span: None,
    }];

    while let Some(step) = stack.pop() {
        match step {
            MergeStep::Exit { canon } => {
                states.insert(canon.clone(), VisitState::Visited);
                if let Some(prog) = parsed.remove(&canon) {
                    for decl in prog.decls {
                        if !matches!(decl, Decl::Import(_)) {
                            merged_decls.push(decl);
                        }
                    }
                }
            }
            MergeStep::Enter {
                raw_path,
                is_entry,
                import_span,
            } => {
                if !is_entry && !is_valid_import_path(&raw_path) {
                    return Err(Diagnostic::new(
                        "E0101",
                        import_span,
                        format!(
                            "invalid import path '{raw_path}'; expected safe relative '.dana' path"
                        ),
                    ));
                }
                let canon = bundle.resolve_alias(&raw_path).to_owned();
                match states.get(&canon) {
                    Some(VisitState::Visited) => continue,
                    Some(VisitState::Visiting) => {
                        return Err(Diagnostic::new(
                            "E0101",
                            import_span,
                            format!("import cycle involving '{raw_path}'"),
                        ));
                    }
                    None => {}
                }
                if sources.len() >= MAX_IMPORT_FILES {
                    return Err(Diagnostic::new(
                        "E0101",
                        import_span,
                        format!("program exceeds maximum imported file limit ({MAX_IMPORT_FILES})"),
                    ));
                }
                let Some(bytes) = bundle.bytes_for(&canon) else {
                    return Err(Diagnostic::new(
                        "E0101",
                        import_span,
                        format!("imported file '{raw_path}' not found"),
                    ));
                };
                let display_name = if is_entry && !bundle.entry_named {
                    None
                } else {
                    Some(canon.clone())
                };
                let (file_id, _) = decode_and_register(sources, display_name, bytes)?;
                let text = sources.get(file_id).map_or("", |f| f.text.as_str());
                let tokens = lexer::lex_with_file(file_id, text)?;
                let prog = parser::parse(tokens)?;
                if !is_entry {
                    check_imported_module_auditability(&canon, &prog)?;
                }
                let child_imports: Vec<(String, Span)> = prog
                    .decls
                    .iter()
                    .filter_map(|d| match d {
                        Decl::Import(imp) => Some((imp.path.clone(), imp.path_span)),
                        _ => None,
                    })
                    .collect();
                states.insert(canon.clone(), VisitState::Visiting);
                parsed.insert(canon.clone(), prog);
                stack.push(MergeStep::Exit { canon });
                for (child_path, child_span) in child_imports.into_iter().rev() {
                    stack.push(MergeStep::Enter {
                        raw_path: child_path,
                        is_entry: false,
                        import_span: Some(child_span),
                    });
                }
            }
        }
    }

    Ok(Program {
        decls: merged_decls,
    })
}
