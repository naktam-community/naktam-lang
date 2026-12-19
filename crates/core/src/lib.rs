pub mod term;
use ExprKind::*;
pub use naktam_syntax::{Diagnostic, Expr, ExprKind, Fields, Item, ItemKind, Mode, Pattern, Span};
use std::collections::BTreeMap;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub items: Vec<Item>,
    pub types: BTreeMap<String, Expr>,
    pub constructors: BTreeMap<String, (String, usize)>,
    pub keys: Vec<String>,
}

pub fn spine(mut e: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut args = vec![];
    while let App(f, x) = &e.kind {
        args.push(x.as_ref());
        e = f
    }
    args.reverse();
    (e, args)
}
pub fn arity(mut ty: &Expr) -> usize {
    let mut a = 0;
    while let Pi(m, _, _, rest) = &ty.kind {
        a += usize::from(*m == Mode::Explicit);
        ty = rest
    }
    a
}
pub fn simple_type(e: &Expr) -> Option<Expr> {
    Some(
        match &e.kind {
            Num(_) => Var("Nat".into()),
            Text(_) | Concat(_) => Var("Text".into()),
            Var(x) if matches!(&**x, "True" | "False") => Var("Bool".into()),
            Binary(op, ..) => Var(match &**op {
                "==" | "!=" => "Bool",
                "+" | "-" | "*" | "/" => "Nat",
                _ => "Prop",
            }
            .into()),
            Record(false, f) => Record(
                true,
                f.iter()
                    .map(|(k, v)| Some((k.clone(), simple_type(v)?)))
                    .collect::<Option<_>>()?,
            ),
            App(f, _) if matches!(&f.kind, Var(n) if n == "drv") => Var("Drv".into()),
            Block(_, end) => return simple_type(end),
            _ => return None,
        }
        .into(),
    )
}
