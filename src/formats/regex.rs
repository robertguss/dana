//! Pure-Rust linear-time Thompson NFA regular expression engine (`src/formats/regex.rs`)
//! plus RFC 9535-style JSONPath extraction (`json_get_path`).
//!
//! Guaranteed $O(|text| \cdot |pattern|)$ execution with ZERO catastrophic backtracking (ReDoS-proof).

use crate::formats::json::{JsonValue, parse_json, to_json_compact};

const MAX_NFA_INSTS: usize = 16_384;

#[derive(Clone, Debug)]
enum Inst {
    Char(char),
    Any,
    Class {
        negated: bool,
        ranges: Vec<(u32, u32)>,
    },
    AnchorStart,
    AnchorEnd,
    Split(usize, usize),
    Jump(usize),
    Save(usize),
    Match,
}

impl Inst {
    fn consumes(&self, ch: Option<char>) -> bool {
        let Some(ch) = ch else {
            return false;
        };
        match self {
            Self::Char(expected) => ch == *expected,
            Self::Any => ch != '\n',
            Self::Class { negated, ranges } => {
                let ch = ch as u32;
                let i = ranges.partition_point(|&(_, hi)| hi < ch);
                ranges.get(i).is_some_and(|&(lo, _)| lo <= ch) ^ *negated
            }
            _ => false,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Regex {
    prog: Vec<Inst>,
    num_groups: usize,
}

impl Regex {
    /// Compile a regular expression pattern into a linear-time Thompson NFA.
    ///
    /// # Errors
    /// Returns an error string on syntax errors or excessive pattern complexity.
    pub fn compile(pattern: &str) -> Result<Self, String> {
        let mut p = RegexParser {
            chars: pattern.chars().take(2049).collect(),
            pos: 0,
            prog: Vec::new(),
            num_groups: 0,
            depth: 0,
        };
        if p.chars.len() > 2048 {
            return Err("regex pattern exceeds 2048-character limit".to_string());
        }
        let start_save = p.emit(Inst::Save(0));
        let _ = start_save;
        p.parse_alt()?;
        if p.pos < p.chars.len() {
            return Err(format!(
                "unexpected character `{}` at index {}",
                p.chars[p.pos], p.pos
            ));
        }
        p.emit(Inst::Save(1));
        p.emit(Inst::Match);
        check_nfa_size(p.prog.len())?;
        Ok(Self {
            prog: p.prog,
            num_groups: p.num_groups,
        })
    }

    /// Return `true` if the pattern matches anywhere in `text` (honoring `^`/`$` anchors).
    #[must_use]
    pub fn is_match(&self, text: &str) -> bool {
        self.find_captures(text, 0, &mut 0).is_some()
    }

    /// Find the leftmost-first match byte span `(start, end)` in `text`.
    #[must_use]
    pub fn find(&self, text: &str) -> Option<(usize, usize)> {
        let caps = self.find_captures(text, 0, &mut 0)?;
        Some((caps[0]?, caps[1]?))
    }

    /// Extract capture group `group` (`0` = full match, `1..` = parenthesized groups).
    #[must_use]
    pub fn extract_group(&self, text: &str, group: usize) -> Option<String> {
        if group > self.num_groups {
            return None;
        }
        let caps = self.find_captures(text, 0, &mut 0)?;
        let s = caps.get(group * 2).copied().flatten()?;
        let e = caps.get(group * 2 + 1).copied().flatten()?;
        text.get(s..e).map(str::to_string)
    }

    /// Replace all non-overlapping matches in `text` with `replacement`.
    #[must_use]
    pub fn replace_all(&self, text: &str, replacement: &str) -> String {
        let mut out = String::with_capacity(text.len());
        let mut offset = 0;
        let mut scanned = 0;
        let mut ends = None;
        loop {
            let next = if scanned > text.len().saturating_mul(2) {
                let (base, ends) =
                    ends.get_or_insert_with(|| (offset, self.replacement_ends(text, offset)));
                ends[offset - *base..]
                    .iter()
                    .enumerate()
                    .find_map(|(i, end)| end.map(|end| (offset + i, end)))
            } else {
                self.find_captures(text, offset, &mut scanned)
                    .and_then(|slots| Some((slots[0]?, slots[1]?)))
            };
            let Some((start, end)) = next else {
                break;
            };
            out.push_str(&text[offset..start]);
            out.push_str(replacement);
            offset = end;
            if start == end {
                let Some(ch) = text[end..].chars().next() else {
                    return out;
                };
                out.push(ch);
                offset += ch.len_utf8();
            }
        }
        out.push_str(&text[offset..]);
        out
    }

    fn replacement_ends(&self, text: &str, offset: usize) -> Vec<Option<usize>> {
        let len = self.prog.len();
        let mut ends = vec![None; text.len() - offset + 1];
        let mut next = vec![None; len];
        let mut direct = vec![None; len];
        let mut visited = vec![0; len];
        let mut stack = Vec::new();
        let mut generation = 0usize;
        let chars = std::iter::once((text.len(), None)).chain(
            text[offset..]
                .char_indices()
                .rev()
                .map(|(i, c)| (offset + i, Some(c))),
        );
        for (byte, ch) in chars {
            for (pc, inst) in self.prog.iter().enumerate() {
                direct[pc] = match inst {
                    Inst::Match => Some(byte),
                    Inst::Char(_) | Inst::Any | Inst::Class { .. } if inst.consumes(ch) => {
                        next[pc + 1]
                    }
                    _ => None,
                };
            }
            for (pc, result) in next.iter_mut().enumerate() {
                generation = generation.wrapping_add(1);
                if generation == 0 {
                    visited.fill(0);
                    generation = 1;
                }
                stack.clear();
                stack.push(pc);
                *result = None;
                while let Some(i) = stack.pop() {
                    if visited[i] == generation {
                        continue;
                    }
                    visited[i] = generation;
                    match &self.prog[i] {
                        Inst::Jump(dest) => stack.push(*dest),
                        Inst::Split(a, b) => {
                            stack.push(*b);
                            stack.push(*a);
                        }
                        Inst::Save(_) => stack.push(i + 1),
                        Inst::AnchorStart if byte == 0 => stack.push(i + 1),
                        Inst::AnchorEnd if byte == text.len() => stack.push(i + 1),
                        _ => {
                            if direct[i].is_some() {
                                *result = direct[i];
                                break;
                            }
                        }
                    }
                }
            }
            ends[byte - offset] = next[0];
        }
        ends
    }

    fn find_captures(
        &self,
        text: &str,
        offset: usize,
        scanned: &mut usize,
    ) -> Option<Vec<Option<usize>>> {
        let n_slots = (self.num_groups + 1) * 2;
        let chars = text[offset..]
            .char_indices()
            .map(|(byte, ch)| (offset + byte, Some(ch)))
            .chain(std::iter::once((text.len(), None)));
        let n_inst = self.prog.len();
        let mut cur: Vec<(usize, Vec<Option<usize>>)> = Vec::new();
        let mut visited = vec![0usize; n_inst];
        let mut step_gen = 0usize;
        let mut best: Option<Vec<Option<usize>>> = None;

        for (byte_pos, cur_char) in chars {
            *scanned = scanned.saturating_add(1);
            step_gen += 1;
            if best.is_none() {
                for &(pc, _) in &cur {
                    visited[pc] = step_gen;
                }
                self.add_thread(
                    0,
                    vec![None; n_slots],
                    byte_pos,
                    byte_pos == 0,
                    byte_pos == text.len(),
                    &mut cur,
                    &mut visited,
                    step_gen,
                );
            }
            let next_byte = cur_char.map_or(text.len(), |ch| byte_pos + ch.len_utf8());
            let mut next_threads: Vec<(usize, Vec<Option<usize>>)> = Vec::new();
            step_gen += 1;

            for (pc, slots) in cur {
                match &self.prog[pc] {
                    Inst::Match => {
                        best = Some(slots);
                        break;
                    }
                    inst if inst.consumes(cur_char) => {
                        self.add_thread(
                            pc + 1,
                            slots,
                            next_byte,
                            next_byte == 0,
                            next_byte == text.len(),
                            &mut next_threads,
                            &mut visited,
                            step_gen,
                        );
                    }
                    _ => {}
                }
            }
            cur = next_threads;
            if best.is_some() && cur.is_empty() {
                break;
            }
        }
        best
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "Thompson NFA epsilon-closure helper passes active step context"
    )]
    fn add_thread(
        &self,
        pc: usize,
        slots: Vec<Option<usize>>,
        byte_pos: usize,
        at_start: bool,
        at_end: bool,
        out: &mut Vec<(usize, Vec<Option<usize>>)>,
        visited: &mut [usize],
        step_gen: usize,
    ) {
        let mut stack = vec![(pc, slots)];
        while let Some((cur_pc, mut cur_slots)) = stack.pop() {
            if cur_pc >= self.prog.len() || visited[cur_pc] == step_gen {
                continue;
            }
            visited[cur_pc] = step_gen;
            match &self.prog[cur_pc] {
                Inst::Jump(target) => stack.push((*target, cur_slots)),
                Inst::Split(a, b) => {
                    stack.push((*b, cur_slots.clone()));
                    stack.push((*a, cur_slots));
                }
                Inst::Save(slot) => {
                    if *slot < cur_slots.len() {
                        cur_slots[*slot] = Some(byte_pos);
                    }
                    stack.push((cur_pc + 1, cur_slots));
                }
                Inst::AnchorStart => {
                    if at_start {
                        stack.push((cur_pc + 1, cur_slots));
                    }
                }
                Inst::AnchorEnd => {
                    if at_end {
                        stack.push((cur_pc + 1, cur_slots));
                    }
                }
                _ => out.push((cur_pc, cur_slots)),
            }
        }
    }
}

fn check_nfa_size(len: usize) -> Result<(), String> {
    if len > MAX_NFA_INSTS {
        Err(format!("regex exceeds {MAX_NFA_INSTS} NFA instructions"))
    } else {
        Ok(())
    }
}

fn class_ranges(name: &str) -> Option<&'static [(char, char)]> {
    Some(match name {
        "digit" => &[('0', '9')],
        "word" => &[('0', '9'), ('A', 'Z'), ('_', '_'), ('a', 'z')],
        "space" => &[('\t', '\r'), (' ', ' ')],
        "alnum" => &[('0', '9'), ('A', 'Z'), ('a', 'z')],
        "alpha" => &[('A', 'Z'), ('a', 'z')],
        "ascii" => &[('\0', '\x7f')],
        "blank" => &[('\t', '\t'), (' ', ' ')],
        "cntrl" => &[('\0', '\x1f'), ('\x7f', '\x7f')],
        "graph" => &[('!', '~')],
        "lower" => &[('a', 'z')],
        "print" => &[(' ', '~')],
        "punct" => &[('!', '/'), (':', '@'), ('[', '`'), ('{', '~')],
        "upper" => &[('A', 'Z')],
        "xdigit" => &[('0', '9'), ('A', 'F'), ('a', 'f')],
        _ => return None,
    })
}

fn shorthand(ch: char) -> Option<(&'static str, bool)> {
    Some((
        match ch.to_ascii_lowercase() {
            'd' => "digit",
            'w' => "word",
            's' => "space",
            _ => return None,
        },
        ch.is_ascii_uppercase(),
    ))
}

fn append_class_ranges(out: &mut Vec<(u32, u32)>, ranges: &[(char, char)], negated: bool) {
    if !negated {
        out.extend(ranges.iter().map(|&(lo, hi)| (lo as u32, hi as u32)));
        return;
    }
    let mut start = 0;
    for &(lo, hi) in ranges {
        let lo = lo as u32;
        if start < lo {
            out.push((start, lo - 1));
        }
        start = hi as u32 + 1;
    }
    out.push((start, char::MAX as u32));
}

fn escaped_literal(ch: char) -> char {
    match ch {
        'n' => '\n',
        't' => '\t',
        'r' => '\r',
        ch => ch,
    }
}

struct RegexParser {
    depth: usize,
    chars: Vec<char>,
    pos: usize,
    prog: Vec<Inst>,
    num_groups: usize,
}

impl RegexParser {
    fn emit(&mut self, inst: Inst) -> usize {
        let idx = self.prog.len();
        self.prog.push(inst);
        idx
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn parse_alt(&mut self) -> Result<(), String> {
        let mut branch_starts = Vec::new();
        let mut branch_jumps = Vec::new();
        loop {
            let split_placeholder = self.emit(Inst::Jump(0));
            let branch_start = self.prog.len();
            branch_starts.push((split_placeholder, branch_start));
            self.parse_concat()?;
            if self.peek() == Some('|') {
                self.pos += 1;
                branch_jumps.push(self.emit(Inst::Jump(0)));
            } else {
                break;
            }
        }
        let end_pc = self.prog.len();
        if branch_starts.len() == 1 {
            let (ph, bs) = branch_starts[0];
            self.prog[ph] = Inst::Jump(bs);
        } else {
            for idx in 0..branch_starts.len() {
                let (ph, bs) = branch_starts[idx];
                if idx + 1 < branch_starts.len() {
                    let next_ph = branch_starts[idx + 1].0;
                    self.prog[ph] = Inst::Split(bs, next_ph);
                } else {
                    self.prog[ph] = Inst::Jump(bs);
                }
            }
            for j in branch_jumps {
                self.prog[j] = Inst::Jump(end_pc);
            }
        }
        Ok(())
    }

    fn parse_concat(&mut self) -> Result<(), String> {
        while let Some(ch) = self.peek() {
            if ch == '|' || ch == ')' {
                break;
            }
            self.parse_quantified()?;
            check_nfa_size(self.prog.len())?;
        }
        Ok(())
    }

    fn parse_quantified(&mut self) -> Result<(), String> {
        let atom_start = self.prog.len();
        let atom_insts = self.capture_atom()?;
        if atom_insts.is_empty() {
            return Ok(());
        }
        match self.peek() {
            Some('*') => {
                self.pos += 1;
                let split_pc = self.emit(Inst::Split(0, 0));
                let body_pc = self.prog.len();
                self.append_relocated(&atom_insts, atom_start);
                self.emit(Inst::Jump(split_pc));
                let after = self.prog.len();
                self.prog[split_pc] = Inst::Split(body_pc, after);
            }
            Some('+') => {
                self.pos += 1;
                let body_pc = self.prog.len();
                self.append_relocated(&atom_insts, atom_start);
                let after = self.prog.len() + 1;
                self.emit(Inst::Split(body_pc, after));
            }
            Some('?') => {
                self.pos += 1;
                let split_pc = self.emit(Inst::Split(0, 0));
                let body_pc = self.prog.len();
                self.append_relocated(&atom_insts, atom_start);
                let after = self.prog.len();
                self.prog[split_pc] = Inst::Split(body_pc, after);
            }
            Some('{') => {
                let (min_n, max_n) = self.parse_brace_quantifier()?;
                let expanded = match max_n {
                    Some(max) => atom_insts
                        .len()
                        .saturating_mul(max)
                        .saturating_add(max - min_n),
                    None => atom_insts
                        .len()
                        .saturating_mul(min_n.saturating_add(1))
                        .saturating_add(2),
                };
                check_nfa_size(self.prog.len().saturating_add(expanded))?;
                for _ in 0..min_n {
                    self.append_relocated(&atom_insts, atom_start);
                }
                match max_n {
                    Some(mx) => {
                        for _ in min_n..mx {
                            let split_pc = self.emit(Inst::Split(0, 0));
                            let body_pc = self.prog.len();
                            self.append_relocated(&atom_insts, atom_start);
                            let after = self.prog.len();
                            self.prog[split_pc] = Inst::Split(body_pc, after);
                        }
                    }
                    None => {
                        let split_pc = self.emit(Inst::Split(0, 0));
                        let body_pc = self.prog.len();
                        self.append_relocated(&atom_insts, atom_start);
                        self.emit(Inst::Jump(split_pc));
                        let after = self.prog.len();
                        self.prog[split_pc] = Inst::Split(body_pc, after);
                    }
                }
            }
            _ => {
                self.append_relocated(&atom_insts, atom_start);
            }
        }
        Ok(())
    }

    fn append_relocated(&mut self, slice: &[Inst], orig_base: usize) {
        let new_base = self.prog.len();
        let shift = new_base as isize - orig_base as isize;
        for inst in slice {
            let rel = match inst {
                Inst::Jump(t) => Inst::Jump((*t as isize + shift) as usize),
                Inst::Split(a, b) => Inst::Split(
                    (*a as isize + shift) as usize,
                    (*b as isize + shift) as usize,
                ),
                other => other.clone(),
            };
            self.prog.push(rel);
        }
    }

    fn capture_atom(&mut self) -> Result<Vec<Inst>, String> {
        let save_len = self.prog.len();
        self.parse_atom()?;
        let slice = self.prog.split_off(save_len);
        Ok(slice)
    }

    fn parse_atom(&mut self) -> Result<(), String> {
        let Some(ch) = self.peek() else {
            return Ok(());
        };
        match ch {
            '^' => {
                self.pos += 1;
                self.emit(Inst::AnchorStart);
            }
            '$' => {
                self.pos += 1;
                self.emit(Inst::AnchorEnd);
            }
            '.' => {
                self.pos += 1;
                self.emit(Inst::Any);
            }
            '(' => {
                self.pos += 1;
                let non_capturing = self.chars.get(self.pos) == Some(&'?')
                    && self.chars.get(self.pos + 1) == Some(&':');
                let grp = if non_capturing {
                    self.pos += 2;
                    None
                } else {
                    self.num_groups += 1;
                    Some(self.num_groups)
                };
                if let Some(g) = grp {
                    self.emit(Inst::Save(g * 2));
                }
                if self.depth >= 128 {
                    return Err("regex group nesting exceeds 128".to_string());
                }
                self.depth += 1;
                self.parse_alt()?;
                self.depth -= 1;
                if self.peek() != Some(')') {
                    return Err("unclosed `(` in regex".to_string());
                }
                self.pos += 1;
                if let Some(g) = grp {
                    self.emit(Inst::Save(g * 2 + 1));
                }
            }
            '[' => {
                let (negated, ranges) = self.parse_char_class()?;
                self.emit(Inst::Class { negated, ranges });
            }
            '\\' => {
                self.pos += 1;
                let Some(esc) = self.peek() else {
                    return Err("trailing `\\` in regex".to_string());
                };
                self.pos += 1;
                if let Some((name, negated)) = shorthand(esc)
                    && let Some(ranges) = class_ranges(name)
                {
                    let mut out = Vec::new();
                    append_class_ranges(&mut out, ranges, false);
                    self.emit(Inst::Class {
                        negated,
                        ranges: out,
                    });
                } else {
                    self.emit(Inst::Char(escaped_literal(esc)));
                }
            }
            '*' | '+' | '?' => {
                return Err(format!(
                    "unexpected quantifier `{ch}` at index {}",
                    self.pos
                ));
            }
            lit => {
                self.pos += 1;
                self.emit(Inst::Char(lit));
            }
        }
        Ok(())
    }

    fn parse_char_class(&mut self) -> Result<(bool, Vec<(u32, u32)>), String> {
        self.pos += 1;
        let negated = self.peek() == Some('^');
        self.pos += usize::from(negated);
        let mut ranges = Vec::new();
        while let Some(ch) = self.peek() {
            if ch == ']' && !ranges.is_empty() {
                self.pos += 1;
                ranges.sort_unstable();
                let mut merged: Vec<(u32, u32)> = Vec::new();
                for (lo, hi) in ranges {
                    if let Some(last) = merged.last_mut()
                        && lo <= last.1 + 1
                    {
                        last.1 = last.1.max(hi);
                    } else {
                        merged.push((lo, hi));
                    }
                }
                return Ok((negated, merged));
            }
            let Some(lo) = self.read_class_atom(&mut ranges)? else {
                continue;
            };
            if self.peek() == Some('-') && self.chars.get(self.pos + 1) != Some(&']') {
                self.pos += 1;
                let hi = self
                    .read_class_atom(&mut ranges)?
                    .ok_or_else(|| "regex class range requires literal endpoints".to_string())?;
                ranges.push((lo.min(hi) as u32, lo.max(hi) as u32));
            } else {
                ranges.push((lo as u32, lo as u32));
            }
        }
        Err("unclosed `[` character class in regex".to_string())
    }

    fn read_class_atom(&mut self, ranges: &mut Vec<(u32, u32)>) -> Result<Option<char>, String> {
        let ch = self
            .peek()
            .ok_or_else(|| "unexpected end of regex class".to_string())?;
        self.pos += 1;
        if ch == '[' && self.peek() == Some(':') {
            self.pos += 1;
            let negated = self.peek() == Some('^');
            self.pos += usize::from(negated);
            let start = self.pos;
            while self.peek().is_some_and(|ch| ch.is_ascii_alphabetic()) {
                self.pos += 1;
            }
            if self.peek() != Some(':') || self.chars.get(self.pos + 1) != Some(&']') {
                return Err("invalid POSIX regex class".to_string());
            }
            let name: String = self.chars[start..self.pos].iter().collect();
            let set =
                class_ranges(&name).ok_or_else(|| format!("unknown POSIX regex class `{name}`"))?;
            self.pos += 2;
            append_class_ranges(ranges, set, negated);
            return Ok(None);
        }
        if ch != '\\' {
            return Ok(Some(ch));
        }
        let esc = self
            .peek()
            .ok_or_else(|| "trailing escape in regex class".to_string())?;
        self.pos += 1;
        if let Some((name, negated)) = shorthand(esc)
            && let Some(set) = class_ranges(name)
        {
            append_class_ranges(ranges, set, negated);
            return Ok(None);
        }
        Ok(Some(escaped_literal(esc)))
    }

    fn parse_brace_quantifier(&mut self) -> Result<(usize, Option<usize>), String> {
        self.pos += 1;
        let start = self.pos;
        while self.peek().is_some_and(|c| c != '}') {
            self.pos += 1;
        }
        if self.peek() != Some('}') {
            return Err("unclosed `{` quantifier in regex".to_string());
        }
        let inner: String = self.chars[start..self.pos].iter().collect();
        self.pos += 1;
        if let Some((a, b)) = inner.split_once(',') {
            let lo = a
                .trim()
                .parse::<usize>()
                .map_err(|_| format!("invalid regex quantifier `{{{inner}}}`"))?;
            let hi = if b.trim().is_empty() {
                None
            } else {
                let h = b
                    .trim()
                    .parse::<usize>()
                    .map_err(|_| format!("invalid regex quantifier `{{{inner}}}`"))?;
                if h < lo || h > MAX_NFA_INSTS {
                    return Err(format!("regex quantifier bounds invalid: `{{{inner}}}`"));
                }
                Some(h)
            };
            if lo > MAX_NFA_INSTS {
                return Err(format!("regex quantifier exceeds {MAX_NFA_INSTS}"));
            }
            Ok((lo, hi))
        } else {
            let n = inner
                .trim()
                .parse::<usize>()
                .map_err(|_| format!("invalid regex quantifier `{{{inner}}}`"))?;
            if n > MAX_NFA_INSTS {
                return Err(format!("regex quantifier exceeds {MAX_NFA_INSTS}"));
            }
            Ok((n, Some(n)))
        }
    }
}

/// Extract a JSON value by simple path (`$.a.b[0].c` or `a.b[0]`), returning `None` if absent.
#[must_use]
pub fn json_get_path(json_text: &str, path: &str) -> Option<String> {
    let root = parse_json(json_text).ok()?;
    let cur = json_path_value(&root, path)?;
    Some(match cur {
        JsonValue::Str(s) => s.clone(),
        JsonValue::Number(n) => n.clone(),
        JsonValue::Bool(b) => b.to_string(),
        JsonValue::Null => "null".to_string(),
        other => to_json_compact(other),
    })
}

pub(crate) fn json_path_value<'a>(root: &'a JsonValue, path: &str) -> Option<&'a JsonValue> {
    let mut cur = root;
    let p_trim = path.trim();
    let trimmed = p_trim.strip_prefix('$').unwrap_or(p_trim);
    let mut rest = trimmed.trim_start_matches('.');
    while !rest.is_empty() {
        if let Some(after_lb) = rest.strip_prefix('[') {
            let rb = after_lb.find(']')?;
            let idx = after_lb[..rb].trim().parse::<usize>().ok()?;
            match cur {
                JsonValue::Array(arr) => cur = arr.get(idx)?,
                _ => return None,
            }
            rest = after_lb[rb + 1..].trim_start_matches('.');
        } else {
            let end = rest.find(['.', '[']).unwrap_or(rest.len());
            let key = &rest[..end];
            cur = cur.get(key)?;
            rest = rest[end..].trim_start_matches('.');
        }
    }
    Some(cur)
}
