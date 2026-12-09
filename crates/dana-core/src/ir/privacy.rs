#![forbid(unsafe_code)]
use super::{check::*, *};
impl TableTy {
    pub fn axes(&self) -> Label {
        self.membership.join(&self.order)
    }
    pub fn all(&self) -> Label {
        self.fields
            .iter()
            .fold(self.axes(), |l, f| l.join(&f.label))
    }
    pub fn field(&self, n: &str) -> Parsed<&Field> {
        self.fields
            .iter()
            .find(|f| f.name == n)
            .ok_or(Code::Invalid)
    }
    pub fn names(&self) -> Vec<String> {
        self.fields.iter().map(|f| f.name.clone()).collect()
    }
    pub fn labels(&self, names: &[String]) -> Parsed<Label> {
        let mut l = bottom();
        for (i, n) in names.iter().enumerate() {
            require(!names[..i].contains(n))?;
            l = l.join(&self.field(n)?.label)
        }
        Ok(l)
    }
    pub fn axes_to(&mut self, l: Label) {
        self.membership = l.clone();
        self.order = l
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
