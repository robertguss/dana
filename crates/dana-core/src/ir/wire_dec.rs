#![forbid(unsafe_code)]
use super::*;

#[derive(Debug, PartialEq, Eq)]
pub enum Token {
    Open,
    Close,
    Atom(String),
    Quoted(String),
}

pub struct Reader(std::vec::IntoIter<Token>);
impl Reader {
    pub fn take(&mut self) -> Parsed<Token> {
        self.0.next().ok_or(Code::Invalid)
    }
    pub fn peek(&self) -> Option<&Token> {
        self.0.as_slice().first()
    }
    pub fn need(&mut self, t: Token) -> Parsed<()> {
        if self.take()? == t {
            Ok(())
        } else {
            Err(Code::Invalid)
        }
    }
    pub fn atom(&mut self) -> Parsed<String> {
        if let Token::Atom(s) = self.take()? {
            Ok(s)
        } else {
            Err(Code::Invalid)
        }
    }
    pub fn open(&mut self) -> Parsed<()> {
        self.need(Token::Open)
    }
    pub fn close(&mut self) -> Parsed<()> {
        self.need(Token::Close)
    }
    pub fn tag(&mut self, s: &str) -> Parsed<()> {
        self.need(Token::Atom(s.into()))
    }
    pub fn read<T: Wire>(&mut self) -> Parsed<T> {
        T::read(self)
    }
}

fn tokens(bytes: &[u8]) -> Parsed<Reader> {
    let s = std::str::from_utf8(bytes)
        .map_err(|_| Code::Invalid)?
        .strip_suffix('\n')
        .ok_or(Code::Invalid)?;
    let mut chars = s.chars().peekable();
    let mut out = vec![];
    while let Some(c) = chars.next() {
        out.push(match c {
            ' ' => continue,
            '(' => Token::Open,
            ')' => Token::Close,
            '"' => {
                let mut v = String::new();
                loop {
                    match chars.next().ok_or(Code::Invalid)? {
                        '"' => break,
                        '\\' => match chars.next().ok_or(Code::Invalid)? {
                            c @ ('"' | '\\') => v.push(c),
                            'u' => {
                                let mut n = 0;
                                for _ in 0..4 {
                                    n = 16 * n
                                        + chars
                                            .next()
                                            .and_then(|c| c.to_digit(16))
                                            .ok_or(Code::Invalid)?
                                }
                                v.push(char::from_u32(n).ok_or(Code::Invalid)?)
                            }
                            _ => return Err(Code::Invalid),
                        },
                        c => v.push(c),
                    }
                }
                Token::Quoted(v)
            }
            _ => {
                let mut v = c.to_string();
                while let Some(c) = chars.next_if(|c| !matches!(c, ' ' | ')' | '(' | '"')) {
                    v.push(c)
                }
                Token::Atom(v)
            }
        })
    }
    Ok(Reader(out.into_iter()))
}
pub fn decode<T: Wire>(bytes: &[u8]) -> Parsed<T> {
    let mut r = tokens(bytes)?;
    let value = T::read(&mut r)?;
    if r.peek().is_some() || encode(&value) != bytes {
        return Err(Code::Invalid);
    }
    Ok(value)
}
pub fn unhex(s: &str) -> Parsed<Vec<u8>> {
    if !s.len().is_multiple_of(2)
        || !s
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        return Err(Code::Invalid);
    }
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).map_err(|_| Code::Invalid))
        .collect()
}
