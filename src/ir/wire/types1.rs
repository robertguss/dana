#![forbid(unsafe_code)]
use super::*;
impl Wire for Binary {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (false, "mul") => {
                let v = Self::Mul;
                Ok(v)
            }
            (false, "div") => {
                let v = Self::Div;
                Ok(v)
            }
            (false, "add") => {
                let v = Self::Add;
                Ok(v)
            }
            (false, "sub") => {
                let v = Self::Sub;
                Ok(v)
            }
            (false, "eq") => {
                let v = Self::Eq;
                Ok(v)
            }
            (false, "ne") => {
                let v = Self::Ne;
                Ok(v)
            }
            (false, "lt") => {
                let v = Self::Lt;
                Ok(v)
            }
            (false, "le") => {
                let v = Self::Le;
                Ok(v)
            }
            (false, "gt") => {
                let v = Self::Gt;
                Ok(v)
            }
            (false, "ge") => {
                let v = Self::Ge;
                Ok(v)
            }
            (false, "and") => {
                let v = Self::And;
                Ok(v)
            }
            (false, "or") => {
                let v = Self::Or;
                Ok(v)
            }
            (false, "default") => {
                let v = Self::Default;
                Ok(v)
            }
            (false, "contains") => {
                let v = Self::Contains;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Mul => "mul".into(),
            Self::Div => "div".into(),
            Self::Add => "add".into(),
            Self::Sub => "sub".into(),
            Self::Eq => "eq".into(),
            Self::Ne => "ne".into(),
            Self::Lt => "lt".into(),
            Self::Le => "le".into(),
            Self::Gt => "gt".into(),
            Self::Ge => "ge".into(),
            Self::And => "and".into(),
            Self::Or => "or".into(),
            Self::Default => "default".into(),
            Self::Contains => "contains".into(),
        }
    }
}
impl Wire for Arm {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (false, "ok") => {
                let v = Self::Ok;
                Ok(v)
            }
            (false, "bad") => {
                let v = Self::Bad;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Ok => "ok".into(),
            Self::Bad => "bad".into(),
        }
    }
}
impl Wire for Kind {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (false, "one") => {
                let v = Self::One;
                Ok(v)
            }
            (false, "many-to-one") => {
                let v = Self::ManyToOne;
                Ok(v)
            }
            (false, "many") => {
                let v = Self::Many;
                Ok(v)
            }
            (false, "left-one") => {
                let v = Self::LeftOne;
                Ok(v)
            }
            (false, "left-many-to-one") => {
                let v = Self::LeftManyToOne;
                Ok(v)
            }
            (false, "left-many") => {
                let v = Self::LeftMany;
                Ok(v)
            }
            (false, "semi") => {
                let v = Self::Semi;
                Ok(v)
            }
            (false, "anti") => {
                let v = Self::Anti;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::One => "one".into(),
            Self::ManyToOne => "many-to-one".into(),
            Self::Many => "many".into(),
            Self::LeftOne => "left-one".into(),
            Self::LeftManyToOne => "left-many-to-one".into(),
            Self::LeftMany => "left-many".into(),
            Self::Semi => "semi".into(),
            Self::Anti => "anti".into(),
        }
    }
}
impl Wire for Mode {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (false, "drop") => {
                let v = Self::Drop;
                Ok(v)
            }
            (false, "mask") => {
                let v = Self::Mask;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Drop => "drop".into(),
            Self::Mask => "mask".into(),
        }
    }
}
impl Wire for Code {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (false, "invalid") => {
                let v = Self::Invalid;
                Ok(v)
            }
            (false, "denied") => {
                let v = Self::Denied;
                Ok(v)
            }
            (false, "shape") => {
                let v = Self::Shape;
                Ok(v)
            }
            (false, "decode") => {
                let v = Self::Decode;
                Ok(v)
            }
            (false, "constraint") => {
                let v = Self::Constraint;
                Ok(v)
            }
            (false, "duplicate") => {
                let v = Self::Duplicate;
                Ok(v)
            }
            (false, "arithmetic") => {
                let v = Self::Arithmetic;
                Ok(v)
            }
            (false, "validation") => {
                let v = Self::Validation;
                Ok(v)
            }
            (false, "pagination") => {
                let v = Self::Pagination;
                Ok(v)
            }
            (false, "pivot") => {
                let v = Self::Pivot;
                Ok(v)
            }
            (false, "assertion") => {
                let v = Self::Assertion;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Invalid => "invalid".into(),
            Self::Denied => "denied".into(),
            Self::Shape => "shape".into(),
            Self::Decode => "decode".into(),
            Self::Constraint => "constraint".into(),
            Self::Duplicate => "duplicate".into(),
            Self::Arithmetic => "arithmetic".into(),
            Self::Validation => "validation".into(),
            Self::Pagination => "pagination".into(),
            Self::Pivot => "pivot".into(),
            Self::Assertion => "assertion".into(),
        }
    }
}
impl Wire for Adapter {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (true, "db") => {
                let v = Self::Db(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "file") => {
                let v = Self::File(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "https") => {
                let v = Self::Https(r.read()?, r.read()?, r.read()?, r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Db(x0, x1) => list(vec!["db".into(), x0.render(), x1.render()]),
            Self::File(x0) => list(vec!["file".into(), x0.render()]),
            Self::Https(x0, x1, x2, x3, x4) => list(vec![
                "https".into(),
                x0.render(),
                x1.render(),
                x2.render(),
                x3.render(),
                set(x4),
            ]),
        }
    }
}
impl Wire for Pages {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (true, "single") => {
                let v = Self::Single(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "page-number") => {
                let v = Self::PageNumber(r.read()?, r.read()?, r.read()?, r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "cursor") => {
                let v = Self::Cursor(r.read()?, r.read()?, r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "link-header") => {
                let v = Self::LinkHeader(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Single(x0) => list(vec!["single".into(), x0.render()]),
            Self::PageNumber(x0, x1, x2, x3, x4) => list(vec![
                "page-number".into(),
                x0.render(),
                x1.render(),
                x2.render(),
                x3.render(),
                x4.render(),
            ]),
            Self::Cursor(x0, x1, x2, x3) => list(vec![
                "cursor".into(),
                x0.render(),
                x1.render(),
                x2.render(),
                x3.render(),
            ]),
            Self::LinkHeader(x0, x1) => list(vec!["link-header".into(), x0.render(), x1.render()]),
        }
    }
}
impl Wire for Destination {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (false, "stdout") => {
                let v = Self::Stdout;
                Ok(v)
            }
            (true, "file") => {
                let v = Self::File(r.read()?, r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "db-upsert") => {
                let v = Self::DbUpsert(r.read()?, r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Stdout => "stdout".into(),
            Self::File(x0, x1, x2) => {
                list(vec!["file".into(), x0.render(), x1.render(), x2.render()])
            }
            Self::DbUpsert(x0, x1, x2) => list(vec![
                "db-upsert".into(),
                x0.render(),
                x1.render(),
                x2.render(),
            ]),
        }
    }
}
fn bindings<T: Wire>(r: &mut Reader) -> Parsed<Vec<(String, T)>> {
    let xs: Vec<(String, T)> = r.read()?;
    unique(xs.iter().map(|x| &x.0))?;
    Ok(xs)
}

impl Wire for Op {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (true, "read") => {
                let v = Self::Read(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "where") => {
                let v = Self::Where(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "select") => {
                let v = Self::Select(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "drop") => {
                let v = Self::Drop(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "rename") => {
                let i = r.read()?;
                let pairs = bindings(r)?;
                unique(pairs.iter().map(|x| &x.1))?;
                let v = Self::Rename(i, pairs);
                r.close()?;
                Ok(v)
            }
            (true, "derive") => {
                let v = Self::Derive(r.read()?, bindings(r)?);
                r.close()?;
                Ok(v)
            }
            (true, "sort") => {
                let v = Self::Sort(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "limit") => {
                let v = Self::Limit(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "distinct") => {
                let v = Self::Distinct(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "dedupe") => {
                let v = Self::Dedupe(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "join") => {
                let v = Self::Join(r.read()?, r.read()?, r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "union") => {
                let v = Self::Union(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "summarize") => {
                let v = Self::Summarize(r.read()?, r.read()?, bindings(r)?);
                r.close()?;
                Ok(v)
            }
            (true, "window") => {
                let v = Self::Window(r.read()?, r.read()?, r.read()?, bindings(r)?);
                r.close()?;
                Ok(v)
            }
            (true, "wider") => {
                let v = Self::Wider(r.read()?, r.read()?, r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "longer") => {
                let v = Self::Longer(r.read()?, r.read()?, r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "redact") => {
                let v = Self::Redact(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "pseudonymize") => {
                let v = Self::Pseudonymize(r.read()?, r.read()?, r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "groups") => {
                let v = Self::Groups(r.read()?, r.read()?, r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "cells") => {
                let v = Self::Cells(r.read()?, r.read()?, r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "shuffle") => {
                let v = Self::Shuffle(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "declassify") => {
                let v = Self::Declassify(r.read()?, r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Read(x0, x1) => list(vec!["read".into(), x0.render(), x1.render()]),
            Self::Where(x0, x1) => list(vec!["where".into(), x0.render(), x1.render()]),
            Self::Select(x0, x1) => list(vec!["select".into(), x0.render(), x1.render()]),
            Self::Drop(x0, x1) => list(vec!["drop".into(), x0.render(), x1.render()]),
            Self::Rename(x0, x1) => list(vec!["rename".into(), x0.render(), x1.render()]),
            Self::Derive(x0, x1) => list(vec!["derive".into(), x0.render(), x1.render()]),
            Self::Sort(x0, x1) => list(vec!["sort".into(), x0.render(), x1.render()]),
            Self::Limit(x0, x1) => list(vec!["limit".into(), x0.render(), x1.render()]),
            Self::Distinct(x0) => list(vec!["distinct".into(), x0.render()]),
            Self::Dedupe(x0, x1) => list(vec!["dedupe".into(), x0.render(), x1.render()]),
            Self::Join(x0, x1, x2, x3) => list(vec![
                "join".into(),
                x0.render(),
                x1.render(),
                x2.render(),
                x3.render(),
            ]),
            Self::Union(x0, x1) => list(vec!["union".into(), x0.render(), x1.render()]),
            Self::Summarize(x0, x1, x2) => list(vec![
                "summarize".into(),
                x0.render(),
                x1.render(),
                x2.render(),
            ]),
            Self::Window(x0, x1, x2, x3) => list(vec![
                "window".into(),
                x0.render(),
                x1.render(),
                x2.render(),
                x3.render(),
            ]),
            Self::Wider(x0, x1, x2, x3) => list(vec![
                "wider".into(),
                x0.render(),
                x1.render(),
                x2.render(),
                x3.render(),
            ]),
            Self::Longer(x0, x1, x2, x3) => list(vec![
                "longer".into(),
                x0.render(),
                x1.render(),
                x2.render(),
                x3.render(),
            ]),
            Self::Redact(x0, x1) => list(vec!["redact".into(), x0.render(), x1.render()]),
            Self::Pseudonymize(x0, x1, x2, x3) => list(vec![
                "pseudonymize".into(),
                x0.render(),
                x1.render(),
                x2.render(),
                x3.render(),
            ]),
            Self::Groups(x0, x1, x2, x3) => list(vec![
                "groups".into(),
                x0.render(),
                x1.render(),
                x2.render(),
                x3.render(),
            ]),
            Self::Cells(x0, x1, x2, x3) => list(vec![
                "cells".into(),
                x0.render(),
                x1.render(),
                x2.render(),
                x3.render(),
            ]),
            Self::Shuffle(x0) => list(vec!["shuffle".into(), x0.render()]),
            Self::Declassify(x0, x1, x2) => list(vec![
                "declassify".into(),
                x0.render(),
                x1.render(),
                x2.render(),
            ]),
        }
    }
}
