#![forbid(unsafe_code)]
use super::*;

type Header = (ScalarTy, Label, Label, ColGrain);
enum Frame {
    Start,
    Finish(Header),
    If,
    Un(Unary),
    Bin(Binary),
    Ter(Ternary),
    Bucket,
    Round,
    Parts(String, Vec<(Expr, String)>),
}
fn pop(xs: &mut Vec<Expr>) -> Parsed<Box<Expr>> {
    xs.pop().map(Box::new).ok_or(Code::Invalid)
}
impl Wire for Expr {
    fn read(r: &mut Reader) -> Parsed<Self> {
        let mut stack = vec![Frame::Start];
        let mut values = vec![];
        let mut term = None;
        while let Some(f) = stack.pop() {
            match f {
                Frame::Start => {
                    r.open()?;
                    r.tag("e")?;
                    stack.push(Frame::Finish((r.read()?, r.read()?, r.read()?, r.read()?)));
                    r.open()?;
                    match r.atom()?.as_str() {
                        "lit" => term = Some(Term::Lit(r.read()?)),
                        "field" => term = Some(Term::Field(r.read()?)),
                        "if" => stack.extend([Frame::If, Frame::Start, Frame::Start, Frame::Start]),
                        "un" => stack.extend([Frame::Un(r.read()?), Frame::Start]),
                        "bin" => stack.extend([Frame::Bin(r.read()?), Frame::Start, Frame::Start]),
                        "ter" => stack.extend([
                            Frame::Ter(r.read()?),
                            Frame::Start,
                            Frame::Start,
                            Frame::Start,
                        ]),
                        "bucket" => stack.extend([Frame::Bucket, Frame::Start]),
                        "round" => stack.extend([Frame::Round, Frame::Start]),
                        "interpolate" => {
                            let s = r.read()?;
                            r.open()?;
                            if r.peek() == Some(&Token::Close) {
                                r.close()?;
                                term = Some(Term::Interpolate(s, vec![]))
                            } else {
                                r.open()?;
                                stack.extend([Frame::Parts(s, vec![]), Frame::Start])
                            }
                        }
                        _ => return Err(Code::Invalid),
                    }
                }
                Frame::Finish((ty, l, e, g)) => {
                    r.close()?;
                    r.close()?;
                    values.push(Expr {
                        ty,
                        label: l,
                        failure: e,
                        grain: g,
                        term: term.take().ok_or(Code::Invalid)?,
                    })
                }
                Frame::Un(op) => term = Some(Term::Un(op, pop(&mut values)?)),
                Frame::Bin(op) => {
                    let b = pop(&mut values)?;
                    term = Some(Term::Bin(op, pop(&mut values)?, b))
                }
                Frame::Ter(op) => {
                    let c = pop(&mut values)?;
                    let b = pop(&mut values)?;
                    term = Some(Term::Ter(op, pop(&mut values)?, b, c))
                }
                Frame::If => {
                    let c = pop(&mut values)?;
                    let b = pop(&mut values)?;
                    term = Some(Term::If(pop(&mut values)?, b, c))
                }
                Frame::Bucket => term = Some(Term::Bucket(pop(&mut values)?, r.read()?)),
                Frame::Round => term = Some(Term::Round(pop(&mut values)?, r.read()?)),
                Frame::Parts(s, mut parts) => {
                    parts.push((*pop(&mut values)?, r.read()?));
                    r.close()?;
                    if r.peek() == Some(&Token::Close) {
                        r.close()?;
                        term = Some(Term::Interpolate(s, parts))
                    } else {
                        r.open()?;
                        stack.extend([Frame::Parts(s, parts), Frame::Start])
                    }
                }
            }
        }
        values.pop().ok_or(Code::Invalid)
    }
    fn render(&self) -> String {
        enum Piece<'a> {
            Node(&'a Expr),
            Text(String),
            Raw(&'static str),
        }
        use Piece::*;
        let mut stack = vec![Node(self)];
        let mut out = String::new();
        while let Some(piece) = stack.pop() {
            match piece {
                Text(s) => out.push_str(&s),
                Raw(s) => out.push_str(s),
                Node(Expr {
                    ty: t,
                    label: l,
                    failure: e,
                    grain: g,
                    term,
                }) => {
                    out.push_str(&format!(
                        "(e {} {} {} {} (",
                        t.render(),
                        l.render(),
                        e.render(),
                        g.render()
                    ));
                    stack.push(Raw("))"));
                    match term {
                        Term::Lit(v) => stack.push(Text(format!("lit {}", v.render()))),
                        Term::Field(v) => stack.push(Text(format!("field {}", v.render()))),
                        Term::If(a, b, c) => stack.extend([
                            Node(c),
                            Raw(" "),
                            Node(b),
                            Raw(" "),
                            Node(a),
                            Raw("if "),
                        ]),
                        Term::Un(op, a) => {
                            stack.extend([Node(a), Text(format!("un {} ", op.render()))])
                        }
                        Term::Bin(op, a, b) => stack.extend([
                            Node(b),
                            Raw(" "),
                            Node(a),
                            Text(format!("bin {} ", op.render())),
                        ]),
                        Term::Ter(op, a, b, c) => stack.extend([
                            Node(c),
                            Raw(" "),
                            Node(b),
                            Raw(" "),
                            Node(a),
                            Text(format!("ter {} ", op.render())),
                        ]),
                        Term::Bucket(a, n) | Term::Round(a, n) => stack.extend([
                            Text(format!(" {n}")),
                            Node(a),
                            Raw(if matches!(term, Term::Bucket(..)) {
                                "bucket "
                            } else {
                                "round "
                            }),
                        ]),
                        Term::Interpolate(s, parts) => {
                            stack.push(Raw(")"));
                            for (i, (e, s)) in parts.iter().enumerate().rev() {
                                stack.extend([
                                    Text(format!(" {})", s.render())),
                                    Node(e),
                                    Raw(if i == 0 { "(" } else { " (" }),
                                ])
                            }
                            stack.push(Text(format!("interpolate {} (", s.render())))
                        }
                    }
                }
            }
        }
        out
    }
}

impl Drop for Expr {
    fn drop(&mut self) {
        fn detach(e: &mut Expr, stack: &mut Vec<Expr>) {
            if matches!(e.term, Term::Field(_) | Term::Lit(_)) {
                return;
            }
            match std::mem::replace(&mut e.term, Term::Field(String::new())) {
                Term::If(a, b, c) | Term::Ter(_, a, b, c) => stack.extend([*a, *b, *c]),
                Term::Bin(_, a, b) => stack.extend([*a, *b]),
                Term::Un(_, a) | Term::Bucket(a, _) | Term::Round(a, _) => stack.push(*a),
                Term::Interpolate(_, parts) => stack.extend(parts.into_iter().map(|p| p.0)),
                Term::Field(_) | Term::Lit(_) => (),
            }
        }
        let mut stack = vec![];
        detach(self, &mut stack);
        while let Some(mut child) = stack.pop() {
            detach(&mut child, &mut stack)
        }
    }
}
