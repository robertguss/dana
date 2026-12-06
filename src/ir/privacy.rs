#![forbid(unsafe_code)]
use super::{check::*, *};
impl TableTy {
    pub fn axes(&self) -> Label {
        self.1.join(&self.2)
    }
    pub fn all(&self) -> Label {
        self.0.iter().fold(self.axes(), |l, f| l.join(&f.2))
    }
    pub fn field(&self, n: &str) -> Parsed<&Field> {
        self.0.iter().find(|f| f.0 == n).ok_or(Code::Invalid)
    }
    pub fn names(&self) -> Vec<String> {
        self.0.iter().map(|f| f.0.clone()).collect()
    }
    pub fn labels(&self, names: &[String]) -> Parsed<Label> {
        let mut l = bottom();
        for (i, n) in names.iter().enumerate() {
            require(!names[..i].contains(n))?;
            l = l.join(&self.field(n)?.2)
        }
        Ok(l)
    }
    pub fn axes_to(&mut self, l: Label) {
        self.1 = l.clone();
        self.2 = l
    }
}
impl Order {
    pub fn name(&self) -> &String {
        match self {
            Self::Asc(n) | Self::Desc(n) => n,
        }
    }
}
impl Kind {
    pub fn outer(self) -> bool {
        matches!(self, Self::LeftOne | Self::LeftManyToOne | Self::LeftMany)
    }
}
