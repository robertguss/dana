#![forbid(unsafe_code)]

pub const MAX_PATTERN_BYTES: usize = 128;
pub const MAX_NFA_STATES: usize = 256;
pub const MAX_PATTERN_DEPTH: usize = 16;
pub const MAX_QUANTIFIER_REP: usize = 64;
pub const MAX_COMPILE_STEPS: usize = 1024;

#[derive(Clone, Debug, PartialEq, Eq)]
enum CharMatch {
    Any,
    Lit(char),
    Digit,
    Word,
    Space,
    Class {
        negated: bool,
        ranges: Vec<(char, char)>,
    },
}

impl CharMatch {
    fn matches(&self, c: char) -> bool {
        match self {
            Self::Any => true,
            Self::Lit(k) => *k == c,
            Self::Digit => c.is_ascii_digit(),
            Self::Word => c.is_ascii_alphanumeric() || c == '_',
            Self::Space => matches!(c, ' ' | '\t' | '\n' | '\r'),
            Self::Class { negated, ranges } => {
                let hit = ranges.iter().any(|&(lo, hi)| lo <= c && c <= hi);
                if *negated { !hit } else { hit }
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum NfaState {
    Match(CharMatch, usize),
    Split(usize, usize),
    Jump(usize),
    Accept,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum PatNode {
    Empty,
    Atom(CharMatch),
    Seq(Vec<PatNode>),
    Alt(Vec<PatNode>),
    Repeat {
        node: Box<PatNode>,
        min: usize,
        max: Option<usize>,
    },
}

struct Parser<'a> {
    chars: &'a [char],
    pos: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn next(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.pos += 1;
        Some(c)
    }

    fn parse_alt(&mut self) -> Result<PatNode, ()> {
        let mut branches = vec![self.parse_seq()?];
        while self.peek() == Some('|') {
            self.next();
            branches.push(self.parse_seq()?);
        }
        if branches.len() == 1 {
            Ok(branches.remove(0))
        } else {
            Ok(PatNode::Alt(branches))
        }
    }

    fn parse_seq(&mut self) -> Result<PatNode, ()> {
        let mut items = Vec::new();
        while let Some(c) = self.peek() {
            if matches!(c, '|' | ')') {
                break;
            }
            let atom = self.parse_atom()?;
            let quant = self.parse_quantifier(atom)?;
            items.push(quant);
        }
        match items.len() {
            0 => Ok(PatNode::Empty),
            1 => Ok(items.remove(0)),
            _ => Ok(PatNode::Seq(items)),
        }
    }

    fn parse_atom(&mut self) -> Result<PatNode, ()> {
        let c = self.next().ok_or(())?;
        match c {
            '(' => {
                if self.depth >= MAX_PATTERN_DEPTH {
                    return Err(());
                }
                self.depth += 1;
                let inner = self.parse_alt()?;
                self.depth -= 1;
                if self.next() != Some(')') {
                    return Err(());
                }
                Ok(inner)
            }
            '[' => self.parse_class().map(PatNode::Atom),
            '.' => Ok(PatNode::Atom(CharMatch::Any)),
            '\\' => self.parse_escape().map(PatNode::Atom),
            '*' | '+' | '?' | '{' | '}' | ']' | '^' | '$' | '|' | ')' => Err(()),
            lit => Ok(PatNode::Atom(CharMatch::Lit(lit))),
        }
    }

    fn parse_escape(&mut self) -> Result<CharMatch, ()> {
        let c = self.next().ok_or(())?;
        match c {
            'd' => Ok(CharMatch::Digit),
            'w' => Ok(CharMatch::Word),
            's' => Ok(CharMatch::Space),
            '\\' | '.' | '-' | '[' | ']' | '(' | ')' | '{' | '}' | '*' | '+' | '?' | '|' | '^'
            | '$' => Ok(CharMatch::Lit(c)),
            _ => Err(()),
        }
    }

    fn parse_class_char(&mut self) -> Result<char, ()> {
        let c = self.next().ok_or(())?;
        if c == '\\' {
            let e = self.next().ok_or(())?;
            match e {
                '\\' | '.' | '-' | '[' | ']' | '(' | ')' | '{' | '}' | '*' | '+' | '?' | '|'
                | '^' | '$' => Ok(e),
                _ => Err(()),
            }
        } else {
            Ok(c)
        }
    }

    fn parse_class(&mut self) -> Result<CharMatch, ()> {
        let negated = if self.peek() == Some('^') {
            self.next();
            true
        } else {
            false
        };
        let mut ranges = Vec::new();
        while let Some(c) = self.peek() {
            if c == ']' {
                self.next();
                if ranges.is_empty() {
                    return Err(());
                }
                return Ok(CharMatch::Class { negated, ranges });
            }
            if c == '\\' {
                let save = self.pos;
                self.next();
                match self.peek() {
                    Some('d') => {
                        self.next();
                        ranges.push(('0', '9'));
                        continue;
                    }
                    Some('w') => {
                        self.next();
                        ranges.push(('0', '9'));
                        ranges.push(('A', 'Z'));
                        ranges.push(('a', 'z'));
                        ranges.push(('_', '_'));
                        continue;
                    }
                    Some('s') => {
                        self.next();
                        ranges.push((' ', ' '));
                        ranges.push(('\t', '\t'));
                        ranges.push(('\n', '\n'));
                        ranges.push(('\r', '\r'));
                        continue;
                    }
                    _ => self.pos = save,
                }
            }
            let lo = self.parse_class_char()?;
            if self.peek() == Some('-') && self.chars.get(self.pos + 1).copied() != Some(']') {
                self.next();
                let hi = self.parse_class_char()?;
                if lo > hi {
                    return Err(());
                }
                ranges.push((lo, hi));
            } else {
                ranges.push((lo, lo));
            }
        }
        Err(())
    }

    fn parse_nat(&mut self) -> Result<usize, ()> {
        let start = self.pos;
        let mut n = 0usize;
        while let Some(c) = self.peek() {
            if !c.is_ascii_digit() {
                break;
            }
            self.next();
            let d = (c as u8 - b'0') as usize;
            n = n.checked_mul(10).and_then(|x| x.checked_add(d)).ok_or(())?;
            if n > MAX_QUANTIFIER_REP {
                return Err(());
            }
        }
        if self.pos == start { Err(()) } else { Ok(n) }
    }

    fn parse_quantifier(&mut self, atom: PatNode) -> Result<PatNode, ()> {
        let res = match self.peek() {
            Some('*') => {
                self.next();
                PatNode::Repeat {
                    node: Box::new(atom),
                    min: 0,
                    max: None,
                }
            }
            Some('+') => {
                self.next();
                PatNode::Repeat {
                    node: Box::new(atom),
                    min: 1,
                    max: None,
                }
            }
            Some('?') => {
                self.next();
                PatNode::Repeat {
                    node: Box::new(atom),
                    min: 0,
                    max: Some(1),
                }
            }
            Some('{') => {
                self.next();
                let min = self.parse_nat()?;
                let max = if self.peek() == Some(',') {
                    self.next();
                    if self.peek() == Some('}') {
                        None
                    } else {
                        let hi = self.parse_nat()?;
                        if hi < min {
                            return Err(());
                        }
                        Some(hi)
                    }
                } else {
                    Some(min)
                };
                if self.next() != Some('}') {
                    return Err(());
                }
                PatNode::Repeat {
                    node: Box::new(atom),
                    min,
                    max,
                }
            }
            _ => return Ok(atom),
        };
        if matches!(self.peek(), Some('*' | '+' | '?' | '{')) {
            return Err(());
        }
        Ok(res)
    }
}

struct Nfa {
    states: Vec<NfaState>,
    start: usize,
    accept: usize,
}

fn push_state(states: &mut Vec<NfaState>, st: NfaState) -> Result<usize, ()> {
    if states.len() >= MAX_NFA_STATES {
        return Err(());
    }
    let idx = states.len();
    states.push(st);
    Ok(idx)
}

fn is_empty_node(node: &PatNode) -> bool {
    match node {
        PatNode::Empty => true,
        PatNode::Atom(_) => false,
        PatNode::Seq(items) => items.iter().all(is_empty_node),
        PatNode::Alt(branches) => !branches.is_empty() && branches.iter().all(is_empty_node),
        PatNode::Repeat { node, max, .. } => *max == Some(0) || is_empty_node(node),
    }
}

fn compile_node(
    node: &PatNode,
    next_state: usize,
    states: &mut Vec<NfaState>,
    steps_left: &mut usize,
) -> Result<usize, ()> {
    if *steps_left == 0 {
        return Err(());
    }
    *steps_left -= 1;
    match node {
        PatNode::Empty => Ok(next_state),
        PatNode::Atom(m) => push_state(states, NfaState::Match(m.clone(), next_state)),
        PatNode::Seq(items) => {
            let mut target = next_state;
            for item in items.iter().rev() {
                target = compile_node(item, target, states, steps_left)?;
            }
            Ok(target)
        }
        PatNode::Alt(branches) => {
            let mut compiled = Vec::with_capacity(branches.len());
            for b in branches {
                compiled.push(compile_node(b, next_state, states, steps_left)?);
            }
            let mut acc = compiled.pop().ok_or(())?;
            while let Some(entry) = compiled.pop() {
                acc = push_state(states, NfaState::Split(entry, acc))?;
            }
            Ok(acc)
        }
        PatNode::Repeat { node, min, max } => {
            if *max == Some(0) || is_empty_node(node) {
                return Ok(next_state);
            }
            let mut target = match max {
                None => {
                    let split_idx = push_state(states, NfaState::Jump(next_state))?;
                    let body = compile_node(node, split_idx, states, steps_left)?;
                    states[split_idx] = NfaState::Split(body, next_state);
                    split_idx
                }
                Some(hi) => {
                    let mut opt_target = next_state;
                    for _ in *min..*hi {
                        let body = compile_node(node, opt_target, states, steps_left)?;
                        opt_target = push_state(states, NfaState::Split(body, opt_target))?;
                    }
                    opt_target
                }
            };
            for _ in 0..*min {
                target = compile_node(node, target, states, steps_left)?;
            }
            Ok(target)
        }
    }
}

fn strip_anchors(pat: &str) -> &str {
    let s = pat.strip_prefix('^').unwrap_or(pat);
    if let Some(before) = s.strip_suffix('$') {
        let backslashes = before.chars().rev().take_while(|&c| c == '\\').count();
        if backslashes % 2 == 0 {
            return before;
        }
    }
    s
}

fn compile_pattern(pat: &str) -> Result<Nfa, ()> {
    if pat.is_empty()
        || pat.len() > MAX_PATTERN_BYTES
        || !pat.chars().all(|c| (c as u32) >= 32 && (c as u32) != 127)
    {
        return Err(());
    }
    let stripped = strip_anchors(pat);
    if stripped.is_empty() {
        return Err(());
    }
    let chars: Vec<char> = stripped.chars().collect();
    let mut parser = Parser {
        chars: &chars,
        pos: 0,
        depth: 0,
    };
    let ast = parser.parse_alt()?;
    if parser.pos != chars.len() {
        return Err(());
    }
    let mut states = Vec::new();
    let accept = push_state(&mut states, NfaState::Accept)?;
    let mut steps_left = MAX_COMPILE_STEPS;
    let start = compile_node(&ast, accept, &mut states, &mut steps_left)?;
    Ok(Nfa {
        states,
        start,
        accept,
    })
}

pub fn valid_pattern(pat: &str) -> bool {
    compile_pattern(pat).is_ok()
}

fn add_epsilon_closure(states: &[NfaState], active: &mut [bool], seed: usize) {
    let mut stack = Vec::new();
    if !active[seed] {
        active[seed] = true;
        stack.push(seed);
    }
    while let Some(s) = stack.pop() {
        match states[s] {
            NfaState::Jump(a) => {
                if !active[a] {
                    active[a] = true;
                    stack.push(a);
                }
            }
            NfaState::Split(a, b) => {
                if !active[a] {
                    active[a] = true;
                    stack.push(a);
                }
                if !active[b] {
                    active[b] = true;
                    stack.push(b);
                }
            }
            NfaState::Match(..) | NfaState::Accept => {}
        }
    }
}

pub fn match_pattern(pat: &str, input: &str) -> bool {
    let Ok(nfa) = compile_pattern(pat) else {
        return false;
    };
    let n = nfa.states.len();
    let mut curr = vec![false; n];
    let mut next = vec![false; n];
    add_epsilon_closure(&nfa.states, &mut curr, nfa.start);
    for ch in input.chars() {
        next.fill(false);
        let mut any = false;
        for (idx, &is_on) in curr.iter().enumerate() {
            if is_on
                && let NfaState::Match(ref matcher, out) = nfa.states[idx]
                && matcher.matches(ch)
            {
                add_epsilon_closure(&nfa.states, &mut next, out);
                any = true;
            }
        }
        std::mem::swap(&mut curr, &mut next);
        if !any {
            return false;
        }
    }
    curr[nfa.accept]
}
