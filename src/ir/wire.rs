#![forbid(unsafe_code)]
use super::*;

const _: () = assert!(usize::BITS == 64);

pub type Parsed<T> = std::result::Result<T, Code>;
pub trait Wire: Sized {
    fn read(r: &mut Reader) -> Parsed<Self>;
    fn render(&self) -> String;
}
pub(crate) fn list(items: Vec<String>) -> String {
    format!("({})", items.join(" "))
}
macro_rules! atom {($($t:ty),*)=>{$(impl Wire for $t{
 fn read(r:&mut Reader)->Parsed<Self>{r.atom()?.parse().map_err(|_|Code::Invalid)}
 fn render(&self)->String{self.to_string()}
})*}}
atom!(bool, usize, u64, i128, i64, i32);
impl Wire for String {
    fn read(r: &mut Reader) -> Parsed<Self> {
        if let Token::Quoted(s) = r.take()? {
            Ok(s)
        } else {
            Err(Code::Invalid)
        }
    }
    fn render(&self) -> String {
        quote(self)
    }
}
impl Wire for Digest {
    fn read(r: &mut Reader) -> Parsed<Self> {
        unhex(&String::read(r)?)?
            .try_into()
            .map_err(|_| Code::Invalid)
    }
    fn render(&self) -> String {
        quote(&hex(self))
    }
}
impl<T: Wire> Wire for Vec<T> {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let mut v = vec![];
        while r.peek() != Some(&Token::Close) {
            v.push(r.read()?)
        }
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(self.iter().map(Wire::render).collect())
    }
}
impl<T: Wire> Wire for Option<T> {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = if r.peek() == Some(&Token::Close) {
            None
        } else {
            Some(r.read()?)
        };
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(self.iter().map(Wire::render).collect())
    }
}
impl<A: Wire, B: Wire> Wire for (A, B) {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = (r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![self.0.render(), self.1.render()])
    }
}
impl<A: Wire, B: Wire, C: Wire> Wire for (A, B, C) {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let v = (r.read()?, r.read()?, r.read()?);
        r.close()?;
        Ok(v)
    }
    fn render(&self) -> String {
        list(vec![self.0.render(), self.1.render(), self.2.render()])
    }
}
impl Value {
    pub fn valid(&self) -> bool {
        match (&self.0.0, &self.1) {
            (_, Payload::None) => self.0.1,
            (Base::Int, Payload::Int(_))
            | (Base::Bool, Payload::Bool(_))
            | (Base::Text, Payload::Text(_))
            | (Base::Bytes, Payload::Bytes(_))
            | (Base::Duration, Payload::Duration(_)) => true,
            (Base::Decimal, Payload::Decimal(n)) => *n != i128::MIN,
            (Base::Float, Payload::Float(bits)) => {
                f64::from_bits(*bits).is_finite() && *bits != 1 << 63
            }
            (Base::Date, Payload::Date(n)) => (-719162..=2932896).contains(n),
            (Base::Timestamp, Payload::Timestamp(n)) => {
                (-62135596800000000i64..253402300800000000).contains(n)
            }
            _ => false,
        }
    }
}
impl Wire for Value {
    fn read(r: &mut Reader) -> Parsed<Self> {
        r.open()?;
        let ty = ScalarTy::read(r)?;
        let p = if matches!(r.peek(),Some(Token::Atom(a)) if a=="none") {
            r.tag("none")?;
            Payload::None
        } else {
            match ty.0 {
                Base::Int => Payload::Int(r.read()?),
                Base::Decimal => Payload::Decimal(r.read()?),
                Base::Bool => Payload::Bool(r.read()?),
                Base::Text => Payload::Text(r.read()?),
                Base::Bytes => Payload::Bytes(unhex(&String::read(r)?)?),
                Base::Float => Payload::Float(u64::from_be_bytes(
                    unhex(&String::read(r)?)?
                        .try_into()
                        .map_err(|_| Code::Invalid)?,
                )),
                Base::Duration => Payload::Duration(r.read()?),
                Base::Date => Payload::Date(r.read()?),
                Base::Timestamp => Payload::Timestamp(r.read()?),
            }
        };
        r.close()?;
        let value = Value(ty, p);
        value.valid().then_some(value).ok_or(Code::Invalid)
    }
    fn render(&self) -> String {
        list(vec![
            self.0.render(),
            match &self.1 {
                Payload::None => "none".into(),
                Payload::Int(n) | Payload::Timestamp(n) | Payload::Duration(n) => n.render(),
                Payload::Decimal(n) => n.render(),
                Payload::Bool(b) => b.render(),
                Payload::Date(n) => n.render(),
                Payload::Text(s) => s.render(),
                Payload::Bytes(b) => quote(&hex(b)),
                Payload::Float(b) => quote(&hex(&b.to_be_bytes())),
            },
        ])
    }
}
fn set<T: Wire>(xs: &[T]) -> String {
    let mut v: Vec<_> = xs.iter().map(Wire::render).collect();
    v.sort();
    v.dedup();
    list(v)
}
fn keys(xs: &[Key]) -> String {
    let mut v: Vec<_> = xs.iter().map(|k| set(k)).collect();
    v.sort();
    v.dedup();
    list(v)
}
mod expr;
mod types0;
mod types1;
mod types2;
fn ordered(mut xs: Vec<String>) -> String {
    xs.sort();
    xs.dedup();
    list(xs)
}
fn unique<T: Ord>(items: impl IntoIterator<Item = T>) -> Parsed<()> {
    let mut seen = std::collections::BTreeSet::new();
    if items.into_iter().all(|x| seen.insert(x)) {
        Ok(())
    } else {
        Err(Code::Invalid)
    }
}
