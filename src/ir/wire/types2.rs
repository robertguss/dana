#![forbid(unsafe_code)]
use super::*;
impl Wire for Order {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (true, "asc") => {
                let v = Self::Asc(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "desc") => {
                let v = Self::Desc(r.read()?);
                r.close()?;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Asc(x0) => list(vec!["asc".into(), x0.render()]),
            Self::Desc(x0) => list(vec!["desc".into(), x0.render()]),
        }
    }
}
impl Wire for Agg {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (true, "count") => {
                let v = Self::Count;
                r.close()?;
                Ok(v)
            }
            (true, "min") => {
                let v = Self::Min(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "max") => {
                let v = Self::Max(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "sum") => {
                let v = Self::Sum(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "mean") => {
                let v = Self::Mean(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "count-distinct") => {
                let v = Self::CountDistinct(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "count-if") => {
                let v = Self::CountIf(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "stddev") => {
                let v = Self::Stddev(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "variance") => {
                let v = Self::Variance(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "median") => {
                let v = Self::Median(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "percentile") => {
                let expr = r.read()?;
                let p: i128 = r.read()?;
                if p == i128::MIN {
                    return Err(Code::Invalid);
                }
                let v = Self::Percentile(expr, p);
                r.close()?;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Count => list(vec!["count".into()]),
            Self::Min(x0) => list(vec!["min".into(), x0.render()]),
            Self::Max(x0) => list(vec!["max".into(), x0.render()]),
            Self::Sum(x0) => list(vec!["sum".into(), x0.render()]),
            Self::Mean(x0) => list(vec!["mean".into(), x0.render()]),
            Self::CountDistinct(x0) => list(vec!["count-distinct".into(), x0.render()]),
            Self::CountIf(x0) => list(vec!["count-if".into(), x0.render()]),
            Self::Stddev(x0) => list(vec!["stddev".into(), x0.render()]),
            Self::Variance(x0) => list(vec!["variance".into(), x0.render()]),
            Self::Median(x0) => list(vec!["median".into(), x0.render()]),
            Self::Percentile(x0, x1) => list(vec!["percentile".into(), x0.render(), x1.render()]),
        }
    }
}
impl Wire for Win {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (true, "lag") => {
                let v = Self::Lag(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "lead") => {
                let v = Self::Lead(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "row-number") => {
                let v = Self::RowNumber;
                r.close()?;
                Ok(v)
            }
            (true, "rank") => {
                let v = Self::Rank;
                r.close()?;
                Ok(v)
            }
            (true, "running-sum") => {
                let v = Self::RunningSum(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "rolling-mean") => {
                let v = Self::RollingMean(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Lag(x0) => list(vec!["lag".into(), x0.render()]),
            Self::Lead(x0) => list(vec!["lead".into(), x0.render()]),
            Self::RowNumber => list(vec!["row-number".into()]),
            Self::Rank => list(vec!["rank".into()]),
            Self::RunningSum(x0) => list(vec!["running-sum".into(), x0.render()]),
            Self::RollingMean(x0, x1) => {
                list(vec!["rolling-mean".into(), x0.render(), x1.render()])
            }
        }
    }
}
impl Wire for Fake {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (true, "rows") => {
                let v = Self::Rows(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "pages") => {
                let v = Self::Pages(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "secret") => {
                let v = Self::Secret(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Rows(x0, x1) => list(vec!["rows".into(), x0.render(), x1.render()]),
            Self::Pages(x0, x1) => list(vec!["pages".into(), x0.render(), x1.render()]),
            Self::Secret(x0, x1) => list(vec!["secret".into(), x0.render(), x1.render()]),
        }
    }
}
impl Wire for Assertion {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (true, "assert") => {
                let v = Self::Assert(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "equal") => {
                let v = Self::Equal(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Assert(x0) => list(vec!["assert".into(), x0.render()]),
            Self::Equal(x0, x1) => list(vec!["equal".into(), x0.render(), x1.render()]),
        }
    }
}
impl Wire for Target {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (true, "file") => {
                let v = Self::File(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "db") => {
                let v = Self::Db(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::File(x0) => list(vec!["file".into(), x0.render()]),
            Self::Db(x0, x1) => list(vec!["db".into(), x0.render(), x1.render()]),
        }
    }
}
impl Wire for Grant {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (true, "allow-read") => {
                let v = Self::AllowRead(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "allow-write") => {
                let v = Self::AllowWrite(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "allow-export") => {
                let v = Self::AllowExport(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "allow-https") => {
                let v = Self::AllowHttps(r.read()?, r.read()?, r.read()?, r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "allow-secret") => {
                let v = Self::AllowSecret(r.read()?);
                r.close()?;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::AllowRead(x0, x1) => list(vec!["allow-read".into(), x0.render(), set(x1)]),
            Self::AllowWrite(x0, x1) => list(vec!["allow-write".into(), x0.render(), set(x1)]),
            Self::AllowExport(x0, x1) => list(vec!["allow-export".into(), x0.render(), set(x1)]),
            Self::AllowHttps(x0, x1, x2, x3, x4) => list(vec![
                "allow-https".into(),
                x0.render(),
                x1.render(),
                x2.render(),
                set(x3),
                set(x4),
            ]),
            Self::AllowSecret(x0) => list(vec!["allow-secret".into(), x0.render()]),
        }
    }
}
impl Wire for Input {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (true, "rows-input") => {
                let v = Self::RowsInput(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "pages-input") => {
                let v = Self::PagesInput(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::RowsInput(x0, x1) => list(vec!["rows-input".into(), x0.render(), x1.render()]),
            Self::PagesInput(x0, x1) => list(vec!["pages-input".into(), x0.render(), x1.render()]),
        }
    }
}
impl Wire for PageMeta {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (false, "stop") => {
                let v = Self::Stop;
                Ok(v)
            }
            (true, "has-more") => {
                let v = Self::HasMore(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "cursor") => {
                let v = Self::Cursor(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "link") => {
                let v = Self::Link(r.read()?);
                r.close()?;
                Ok(v)
            }
            (false, "malformed-meta") => {
                let v = Self::MalformedMeta;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Stop => "stop".into(),
            Self::HasMore(x0) => list(vec!["has-more".into(), x0.render()]),
            Self::Cursor(x0) => list(vec!["cursor".into(), x0.render()]),
            Self::Link(x0) => list(vec!["link".into(), x0.render()]),
            Self::MalformedMeta => "malformed-meta".into(),
        }
    }
}
impl Wire for Record {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (true, "row") => {
                let v = Self::Row(r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "invalid") => {
                let v = Self::Invalid(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Row(x0) => list(vec!["row".into(), x0.render()]),
            Self::Invalid(x0, x1) => list(vec!["invalid".into(), x0.render(), x1.render()]),
        }
    }
}
impl Wire for Result {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let grouped = r.peek() == Some(&Token::Open);
        if grouped {
            r.open()?
        }
        match (grouped, r.atom()?.as_str()) {
            (true, "ok") => {
                r.tag("2.0")?;
                let bags: Vec<Bag> = r.read()?;
                let events = r.read()?;
                let intents: Vec<Intent> = r.read()?;
                unique(bags.iter().map(|x| x.0))?;
                unique(intents.iter().map(|x| x.0))?;
                let v = Self::Ok(bags, events, intents, r.read()?);
                r.close()?;
                Ok(v)
            }
            (true, "error") => {
                r.tag("2.0")?;
                let v = Self::Error(r.read()?, r.read()?);
                r.close()?;
                Ok(v)
            }
            _ => Err(Code::Invalid),
        }
    }
    fn render(&self) -> String {
        match self {
            Self::Ok(x0, x1, x2, x3) => list(vec![
                "ok".into(),
                "2.0".into(),
                x0.render(),
                x1.render(),
                x2.render(),
                x3.render(),
            ]),
            Self::Error(x0, x1) => {
                list(vec!["error".into(), "2.0".into(), x0.render(), x1.render()])
            }
        }
    }
}
