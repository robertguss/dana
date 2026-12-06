#![forbid(unsafe_code)]
use super::*;
impl Wire for ScalarTy {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![self.0.render(), self.1.render()])
    }
}
impl Wire for Label {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![set(&self.0), self.1.render()])
    }
}
impl Wire for Grain {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![keys(&self.0), self.1.render()])
    }
}
impl Wire for Origin {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![self.0.render(), self.1.render()])
    }
}
impl Wire for ColGrain {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![self.0.render(), set(&self.1)])
    }
}
impl Wire for Field {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(r.read()?, r.read()?, r.read()?, r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![
            self.0.render(),
            self.1.render(),
            self.2.render(),
            self.3.render(),
            self.4.render(),
        ])
    }
}
impl Wire for TableTy {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(r.read()?, r.read()?, r.read()?, r.read()?, r.read()?);
        r.close()?;
        unique(v.0.iter().map(|f| &f.0))?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![
            self.0.render(),
            self.1.render(),
            self.2.render(),
            self.3.render(),
            self.4.render(),
        ])
    }
}
impl Wire for SourceTy {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(r.read()?, r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![self.0.render(), self.1.render(), self.2.render()])
    }
}
impl Wire for SinkTy {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(r.read()?, r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![self.0.render(), self.1.render(), set(&self.2)])
    }
}
impl Wire for Program {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        r.tag("dana-ir")?;
        r.tag("2.0")?;
        let v = Self(r.read()?, r.read()?, r.read()?, r.read()?, r.read()?);
        r.close()?;
        unique(v.1.iter().map(|s| &s.0))?;
        unique(v.3.iter().map(|s| &s.0))?;
        unique(v.4.iter().map(|t| &t.0))?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![
            "dana-ir".into(),
            "2.0".into(),
            set(&self.0),
            self.1.render(),
            self.2.render(),
            self.3.render(),
            self.4.render(),
        ])
    }
}
impl Wire for Source {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(r.read()?, r.read()?, r.read()?, r.read()?);
        r.close()?;
        unique(v.2.iter().map(|c| &c.0))?;
        unique(v.2.iter().map(|c| &c.1))?;
        unique(v.3.iter())?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![
            self.0.render(),
            self.1.render(),
            self.2.render(),
            list(self.3.iter().map(|k| set(k)).collect()),
        ])
    }
}
impl Wire for Column {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(
            r.read()?,
            r.read()?,
            r.read()?,
            r.read()?,
            r.read()?,
            r.read()?,
            r.read()?,
        );
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![
            self.0.render(),
            self.1.render(),
            self.2.render(),
            self.3.render(),
            self.4.render(),
            self.5.render(),
            self.6.render(),
        ])
    }
}
impl Wire for Sink {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(r.read()?, r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![self.0.render(), self.1.render(), self.2.render()])
    }
}
impl Wire for Plan {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        r.tag("p")?;
        let v = Self(r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec!["p".into(), self.0.render(), self.1.render()])
    }
}
impl Wire for Test {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(r.read()?, r.read()?, r.read()?);
        r.close()?;
        unique(v.1.iter().map(|f| match f {
            Fake::Secret(k, _) => Err(k),
            Fake::Rows(i, _) | Fake::Pages(i, _) => Ok(i),
        }))?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![self.0.render(), self.1.render(), self.2.render()])
    }
}
impl Wire for Request {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        r.tag("eval")?;
        r.tag("2.0")?;
        let v = Self(r.read()?, r.read()?, r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![
            "eval".into(),
            "2.0".into(),
            self.0.render(),
            self.1.render(),
            self.2.render(),
            self.3.render(),
        ])
    }
}
impl Wire for Environment {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(r.read()?, r.read()?, r.read()?);
        r.close()?;
        unique(v.0.iter().map(|x| match x {
            Input::RowsInput(i, _) | Input::PagesInput(i, _) => i,
        }))?;
        unique(v.1.iter().map(|x| (x.0, x.1)))?;
        unique(v.2.iter().map(|x| (&x.0, x.1, &x.2, &x.3)))?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![self.0.render(), set(&self.1), set(&self.2)])
    }
}
impl Wire for MacEntry {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(r.read()?, r.read()?, r.read()?, r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![
            self.0.render(),
            self.1.render(),
            self.2.render(),
            self.3.render(),
            self.4.render(),
        ])
    }
}
impl Wire for Context {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(
            r.read()?,
            r.read()?,
            r.read()?,
            r.read()?,
            r.read()?,
            r.read()?,
        );
        r.close()?;
        unique(v.4.iter().map(|x| x.0))?;
        unique(v.5.iter().map(|x| x.0))?;
        unique(v.3.iter().map(check::grant_identity))?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![
            self.0.render(),
            self.1.render(),
            self.2.render(),
            set(&self.3),
            ordered(
                self.4
                    .iter()
                    .map(|(i, r, ts)| list(vec![i.render(), r.render(), set(ts)]))
                    .collect(),
            ),
            ordered(
                self.5
                    .iter()
                    .map(|(i, ns)| list(vec![i.render(), set(ns)]))
                    .collect(),
            ),
        ])
    }
}
impl Wire for Page {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        r.tag("page")?;
        let v = Self(r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec!["page".into(), self.0.render(), self.1.render()])
    }
}
impl Wire for LinkTarget {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        r.tag("link-target")?;
        let v = Self(r.read()?, r.read()?, r.read()?, r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![
            "link-target".into(),
            self.0.render(),
            self.1.render(),
            self.2.render(),
            self.3.render(),
            self.4.render(),
        ])
    }
}
impl Wire for RequestEvent {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        r.tag("req")?;
        let v = Self(r.read()?, r.read()?, r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![
            "req".into(),
            self.0.render(),
            self.1.render(),
            self.2.render(),
            self.3.render(),
        ])
    }
}
impl Wire for Intent {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = Self(r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![self.0.render(), self.1.render()])
    }
}
impl Wire for Base {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (false, "int") => {
                let v = Self::Int;
                Ok(v)
            }
            (false, "decimal") => {
                let v = Self::Decimal;
                Ok(v)
            }
            (false, "float") => {
                let v = Self::Float;
                Ok(v)
            }
            (false, "bool") => {
                let v = Self::Bool;
                Ok(v)
            }
            (false, "text") => {
                let v = Self::Text;
                Ok(v)
            }
            (false, "bytes") => {
                let v = Self::Bytes;
                Ok(v)
            }
            (false, "date") => {
                let v = Self::Date;
                Ok(v)
            }
            (false, "timestamp") => {
                let v = Self::Timestamp;
                Ok(v)
            }
            (false, "duration") => {
                let v = Self::Duration;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Int => "int".into(),
            Self::Decimal => "decimal".into(),
            Self::Float => "float".into(),
            Self::Bool => "bool".into(),
            Self::Text => "text".into(),
            Self::Bytes => "bytes".into(),
            Self::Date => "date".into(),
            Self::Timestamp => "timestamp".into(),
            Self::Duration => "duration".into(),
        }
    }
}
impl Wire for Trust {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (false, "trusted") => {
                let v = Self::Trusted;
                Ok(v)
            }
            (false, "untrusted") => {
                let v = Self::Untrusted;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Trusted => "trusted".into(),
            Self::Untrusted => "untrusted".into(),
        }
    }
}
impl Wire for Risk {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (false, "current") => {
                let v = Self::Current;
                Ok(v)
            }
            (false, "fanned-out") => {
                let v = Self::FannedOut;
                Ok(v)
            }
            (false, "non-additive") => {
                let v = Self::NonAdditive;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Current => "current".into(),
            Self::FannedOut => "fanned-out".into(),
            Self::NonAdditive => "non-additive".into(),
        }
    }
}
impl Wire for Gen {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (false, "raw") => {
                let v = Self::Raw;
                Ok(v)
            }
            (false, "bucketed") => {
                let v = Self::Bucketed;
                Ok(v)
            }
            (false, "coarsened") => {
                let v = Self::Coarsened;
                Ok(v)
            }
            (false, "rounded") => {
                let v = Self::Rounded;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Raw => "raw".into(),
            Self::Bucketed => "bucketed".into(),
            Self::Coarsened => "coarsened".into(),
            Self::Rounded => "rounded".into(),
        }
    }
}
impl Wire for Unary {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (false, "neg") => {
                let v = Self::Neg;
                Ok(v)
            }
            (false, "not") => {
                let v = Self::Not;
                Ok(v)
            }
            (false, "trim") => {
                let v = Self::Trim;
                Ok(v)
            }
            (false, "lower") => {
                let v = Self::Lower;
                Ok(v)
            }
            (false, "empty") => {
                let v = Self::Empty;
                Ok(v)
            }
            (false, "coarsen") => {
                let v = Self::Coarsen;
                Ok(v)
            }
            (false, "validate-token") => {
                let v = Self::ValidateToken;
                Ok(v)
            }
            (false, "to-decimal") => {
                let v = Self::ToDecimal;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Neg => "neg".into(),
            Self::Not => "not".into(),
            Self::Trim => "trim".into(),
            Self::Lower => "lower".into(),
            Self::Empty => "empty".into(),
            Self::Coarsen => "coarsen".into(),
            Self::ValidateToken => "validate-token".into(),
            Self::ToDecimal => "to-decimal".into(),
        }
    }
}
