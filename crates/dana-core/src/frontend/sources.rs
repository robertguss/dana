#![forbid(unsafe_code)]
use super::Diagnostic;
use crate::host::sanitize_display;
use std::collections::BTreeMap;

const MAX_EXCERPT_COLS: usize = 160;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Default)]
pub struct FileId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub file: FileId,
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn new(start: usize, end: usize) -> Self {
        Self {
            file: FileId(0),
            start,
            end,
        }
    }

    pub fn in_file(file: FileId, start: usize, end: usize) -> Self {
        Self { file, start, end }
    }

    pub fn join(self, other: Self) -> Self {
        if self.file == other.file {
            Self {
                file: self.file,
                start: self.start.min(other.start),
                end: self.end.max(other.end),
            }
        } else {
            self
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceFile {
    pub name: Option<String>,
    pub text: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SourceMap {
    files: Vec<SourceFile>,
}

impl SourceMap {
    pub fn new() -> Self {
        Self { files: Vec::new() }
    }

    pub fn single(name: Option<String>, text: String) -> Self {
        Self {
            files: vec![SourceFile { name, text }],
        }
    }

    pub fn add(&mut self, name: Option<String>, text: String) -> FileId {
        let id = FileId(self.files.len() as u32);
        self.files.push(SourceFile { name, text });
        id
    }

    pub fn get(&self, id: FileId) -> Option<&SourceFile> {
        self.files.get(id.0 as usize)
    }

    pub fn len(&self) -> usize {
        self.files.len()
    }

    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceBundle {
    pub entry: String,
    pub entry_named: bool,
    pub files: Vec<(String, Vec<u8>)>,
    pub aliases: BTreeMap<String, String>,
}

impl SourceBundle {
    pub fn unnamed(bytes: Vec<u8>) -> Self {
        let entry = "<input>".to_owned();
        Self {
            files: vec![(entry.clone(), bytes)],
            entry,
            entry_named: false,
            aliases: BTreeMap::new(),
        }
    }

    pub fn single(name: String, bytes: Vec<u8>) -> Self {
        Self {
            files: vec![(name.clone(), bytes)],
            entry: name,
            entry_named: true,
            aliases: BTreeMap::new(),
        }
    }

    pub fn multi(
        entry: String,
        files: Vec<(String, Vec<u8>)>,
        aliases: BTreeMap<String, String>,
    ) -> Self {
        Self {
            entry,
            entry_named: true,
            files,
            aliases,
        }
    }

    pub fn resolve_alias<'a>(&'a self, rel: &'a str) -> &'a str {
        self.aliases.get(rel).map_or(rel, String::as_str)
    }

    pub fn bytes_for(&self, rel: &str) -> Option<&[u8]> {
        let canonical = self.resolve_alias(rel);
        self.files
            .iter()
            .find(|(path, _)| path == canonical)
            .map(|(_, bytes)| bytes.as_slice())
    }
}

pub fn line_col(text: &str, byte_offset: usize) -> (usize, usize) {
    let clamped = byte_offset.min(text.len());
    let mut line = 1usize;
    let mut col = 1usize;
    for (i, ch) in text.char_indices() {
        if i >= clamped {
            break;
        }
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

fn floor_char_boundary(text: &str, idx: usize) -> usize {
    let mut pos = idx.min(text.len());
    while pos > 0 && !text.is_char_boundary(pos) {
        pos -= 1;
    }
    pos
}

pub(crate) fn render_diagnostic(
    diag: &Diagnostic,
    sources: Option<&SourceMap>,
    fallback_src: Option<&str>,
) -> String {
    render_diagnostic_opts(diag, sources, fallback_src, true)
}

pub(crate) fn render_diagnostic_without_excerpt(
    diag: &Diagnostic,
    sources: Option<&SourceMap>,
    fallback_src: Option<&str>,
) -> String {
    render_diagnostic_opts(diag, sources, fallback_src, false)
}

fn render_diagnostic_opts(
    diag: &Diagnostic,
    sources: Option<&SourceMap>,
    fallback_src: Option<&str>,
    include_excerpt: bool,
) -> String {
    let resolved = match diag.span {
        Some(sp) => {
            if let Some(map) = sources {
                map.get(sp.file)
                    .map(|f| (sp, f.name.as_deref(), f.text.as_str()))
            } else if sp.file == FileId(0) {
                fallback_src.map(|txt| (sp, None, txt))
            } else {
                None
            }
        }
        None => None,
    };

    let msg = sanitize_display(&diag.message);
    let mut out = if let Some((sp, file_name, text)) = resolved {
        let start = floor_char_boundary(text, sp.start);
        let end = floor_char_boundary(text, sp.end.max(sp.start));
        let (line, col) = line_col(text, start);
        let loc = match file_name {
            Some(name) => format!("{}:{line}:{col}: ", sanitize_display(name)),
            None => format!("{line}:{col}: "),
        };
        let mut s = format!("error[{}]: {loc}{msg}", diag.code);
        if include_excerpt {
            append_excerpt(&mut s, text, line, start, end);
        }
        s
    } else {
        format!("error[{}]: {msg}", diag.code)
    };

    if let Some(detail) = &diag.detail {
        let clean_detail = crate::firewall::sanitize_multiline(detail);
        out.push('\n');
        out.push_str(&clean_detail);
    }

    if let Some(hint) = &diag.hint {
        let clean_hint = sanitize_display(hint);
        out.push_str(&format!("\nhint: {clean_hint}"));
    }
    out
}

fn append_excerpt(out: &mut String, text: &str, line: usize, start: usize, end: usize) {
    let bytes = text.as_bytes();
    let mut line_start = start;
    while line_start > 0 && bytes[line_start - 1] != b'\n' {
        line_start -= 1;
    }
    let mut line_end = start;
    while line_end < bytes.len() && bytes[line_end] != b'\n' {
        line_end += 1;
    }
    if line_end > line_start && bytes[line_end - 1] == b'\r' {
        line_end -= 1;
    }

    let hi_start = start.clamp(line_start, line_end);
    let hi_end = end.clamp(hi_start, line_end);
    let prefix = sanitize_display(&text[line_start..hi_start]);
    let marked = sanitize_display(&text[hi_start..hi_end]);
    let suffix = sanitize_display(&text[hi_end..line_end]);

    let prefix_cols = prefix.chars().count();
    let raw_caret_cols = marked.chars().count().max(1);
    let full = format!("{prefix}{marked}{suffix}");
    let total_cols = full.chars().count();

    let (display_line, pad, carets) = if total_cols <= MAX_EXCERPT_COLS {
        let avail = MAX_EXCERPT_COLS.saturating_sub(prefix_cols).max(1);
        (full, prefix_cols, raw_caret_cols.min(avail))
    } else {
        let win_start = prefix_cols.saturating_sub(40);
        let lead = if win_start > 0 { 3usize } else { 0usize };
        let body_cap = MAX_EXCERPT_COLS.saturating_sub(lead + 3).max(1);
        let win_end = (win_start + body_cap).min(total_cols);
        let slice: String = full
            .chars()
            .skip(win_start)
            .take(win_end - win_start)
            .collect();
        let mut rendered = String::with_capacity(slice.len() + 6);
        if win_start > 0 {
            rendered.push_str("...");
        }
        rendered.push_str(&slice);
        if win_end < total_cols {
            rendered.push_str("...");
        }
        let pad = lead + prefix_cols.saturating_sub(win_start);
        let avail = (win_end.saturating_sub(prefix_cols)).max(1);
        (rendered, pad, raw_caret_cols.min(avail))
    };

    let line_num = line.to_string();
    let gutter = " ".repeat(line_num.len());
    let spaces = " ".repeat(pad);
    let marks = "^".repeat(carets);
    out.push_str(&format!(
        "\n  {line_num} | {display_line}\n  {gutter} | {spaces}{marks}"
    ));
}
