//! Interactive line editor for the safe REPL.

use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

use crate::ffi::tty::{KeyEvent, read_key_event};

#[derive(Debug)]
pub enum ReadLineResult {
    Line(String),
    Interrupted,
    Eof,
}

#[derive(Debug)]
pub struct LineEditor {
    buf: String,
    cursor: usize,
    history: Vec<String>,
    history_idx: Option<usize>,
    draft: String,
}

impl Default for LineEditor {
    fn default() -> Self {
        Self::new()
    }
}

impl LineEditor {
    pub fn new() -> Self {
        Self {
            buf: String::new(),
            cursor: 0,
            history: Vec::new(),
            history_idx: None,
            draft: String::new(),
        }
    }

    pub fn with_history(entries: Vec<String>) -> Self {
        let mut ed = Self::new();
        ed.history = entries;
        ed
    }

    pub fn history(&self) -> &[String] {
        &self.history
    }

    fn byte_cursor(&self) -> usize {
        self.buf
            .char_indices()
            .nth(self.cursor)
            .map_or(self.buf.len(), |(i, _)| i)
    }

    fn move_left(&mut self) {
        self.cursor = self.cursor.saturating_sub(1);
    }

    fn move_right(&mut self) {
        if self.cursor < self.buf.chars().count() {
            self.cursor += 1;
        }
    }

    fn backspace(&mut self) {
        if self.cursor == 0 {
            return;
        }
        let end = self.byte_cursor();
        self.cursor -= 1;
        let start = self.byte_cursor();
        self.buf.replace_range(start..end, "");
    }

    fn delete(&mut self) {
        let start = self.byte_cursor();
        if start == self.buf.len() {
            return;
        }
        let end = self.buf[start..]
            .char_indices()
            .nth(1)
            .map_or(self.buf.len(), |(i, _)| start + i);
        self.buf.replace_range(start..end, "");
    }

    fn insert(&mut self, c: char) {
        let at = self.byte_cursor();
        self.buf.insert(at, c);
        self.cursor += 1;
    }

    fn set_line(&mut self, s: String) {
        self.buf = s;
        self.cursor = self.buf.chars().count();
    }

    fn kill_word_left(&mut self) {
        while self.cursor > 0
            && self.buf[..self.byte_cursor()]
                .chars()
                .last()
                .is_some_and(char::is_whitespace)
        {
            self.backspace();
        }
        while self.cursor > 0
            && self.buf[..self.byte_cursor()]
                .chars()
                .last()
                .is_some_and(|c| !c.is_whitespace())
        {
            self.backspace();
        }
    }

    fn redraw<W: Write>(&self, out: &mut W, prompt: &str) -> io::Result<()> {
        write!(out, "\r\x1b[2K{prompt}{}", self.buf)?;
        let back = self.buf.chars().count().saturating_sub(self.cursor);
        if back > 0 {
            write!(out, "\x1b[{back}D")?;
        }
        out.flush()
    }

    pub fn read_line_events<R: Read, W: Write, F: Fn(&str, usize) -> Vec<String>>(
        &mut self,
        reader: &mut R,
        out: &mut W,
        prompt: &str,
        completer: F,
    ) -> io::Result<ReadLineResult> {
        self.buf.clear();
        self.cursor = 0;
        self.history_idx = None;
        self.draft.clear();
        write!(out, "{prompt}")?;
        out.flush()?;
        loop {
            match read_key_event(reader)? {
                KeyEvent::Enter => {
                    writeln!(out)?;
                    let line = std::mem::take(&mut self.buf);
                    if !line.trim().is_empty() && self.history.last() != Some(&line) {
                        self.history.push(line.clone());
                        if self.history.len() > 2000 {
                            self.history.remove(0);
                        }
                    }
                    return Ok(ReadLineResult::Line(line));
                }
                KeyEvent::Eof => return Ok(ReadLineResult::Eof),
                KeyEvent::CtrlC => {
                    writeln!(out, "^C")?;
                    return Ok(ReadLineResult::Interrupted);
                }
                KeyEvent::CtrlD => {
                    if self.buf.is_empty() {
                        return Ok(ReadLineResult::Eof);
                    }
                    self.delete();
                }
                KeyEvent::Char(c) => self.insert(c),
                KeyEvent::Left => self.move_left(),
                KeyEvent::Right => self.move_right(),
                KeyEvent::Home | KeyEvent::CtrlA => self.cursor = 0,
                KeyEvent::End | KeyEvent::CtrlE => self.cursor = self.buf.chars().count(),
                KeyEvent::Backspace => self.backspace(),
                KeyEvent::Delete => self.delete(),
                KeyEvent::CtrlK => {
                    let at = self.byte_cursor();
                    self.buf.truncate(at);
                }
                KeyEvent::CtrlU => {
                    let at = self.byte_cursor();
                    self.buf.replace_range(..at, "");
                    self.cursor = 0;
                }
                KeyEvent::CtrlW => self.kill_word_left(),
                KeyEvent::CtrlL => write!(out, "\x1b[2J\x1b[H")?,
                KeyEvent::Up => {
                    if self.history.is_empty() {
                        continue;
                    }
                    let idx = match self.history_idx {
                        None => {
                            self.draft = self.buf.clone();
                            self.history.len() - 1
                        }
                        Some(0) => 0,
                        Some(i) => i - 1,
                    };
                    self.history_idx = Some(idx);
                    self.set_line(self.history[idx].clone());
                }
                KeyEvent::Down => {
                    let Some(i) = self.history_idx else { continue };
                    if i + 1 < self.history.len() {
                        self.history_idx = Some(i + 1);
                        self.set_line(self.history[i + 1].clone());
                    } else {
                        self.history_idx = None;
                        self.set_line(self.draft.clone());
                    }
                }
                KeyEvent::Tab => {
                    let matches = completer(&self.buf, self.cursor);
                    if matches.len() == 1 {
                        insert_completion(self, &matches[0]);
                    } else if !matches.is_empty() {
                        let prefix = longest_common_prefix(&matches);
                        if !prefix.is_empty() {
                            insert_completion(self, &prefix);
                        } else {
                            writeln!(out, "\r\n{}", matches.join("  "))?;
                        }
                    }
                }
                KeyEvent::BackTab | KeyEvent::Esc | KeyEvent::PageUp | KeyEvent::PageDown => {}
            }
            self.redraw(out, prompt)?;
        }
    }
}

fn current_word(buf: &str, cursor: usize) -> usize {
    let at = buf.char_indices().nth(cursor).map_or(buf.len(), |(i, _)| i);
    buf[..at]
        .rfind(|c: char| c.is_whitespace() || matches!(c, '(' | '[' | ',' | '|' | '>'))
        .map_or(0, |i| i + 1)
}

fn insert_completion(ed: &mut LineEditor, completion: &str) {
    let start = current_word(&ed.buf, ed.cursor);
    let cur = ed.byte_cursor();
    ed.buf.replace_range(start..cur, completion);
    ed.cursor = ed.buf[..start].chars().count() + completion.chars().count();
}

fn longest_common_prefix(items: &[String]) -> String {
    let Some(first) = items.first() else {
        return String::new();
    };
    let mut n = first.len();
    for item in &items[1..] {
        while n > 0 && !item.starts_with(&first[..n]) {
            n -= 1;
            while n > 0 && !first.is_char_boundary(n) {
                n -= 1;
            }
        }
    }
    first[..n].to_string()
}

pub fn default_history_path() -> PathBuf {
    if let Some(p) = std::env::var_os("DANA_HISTORY_FILE") {
        return PathBuf::from(p);
    }
    std::env::var_os("HOME").map_or_else(
        || PathBuf::from(".dana_history"),
        |h| PathBuf::from(h).join(".dana_history"),
    )
}

pub fn load_history(path: &Path) -> Vec<String> {
    fs::read_to_string(path)
        .map(|s| s.lines().map(str::to_string).collect())
        .unwrap_or_default()
}

pub fn save_history(path: &Path, entries: &[String]) -> io::Result<()> {
    let start = entries.len().saturating_sub(2000);
    fs::write(path, entries[start..].join("\n") + "\n")?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o600))?;
    }
    Ok(())
}
