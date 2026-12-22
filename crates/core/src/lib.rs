/// Literal layouts and stack-safe operations shared by conversion and evaluation.
pub mod compact;
pub mod term;
use ExprKind::*;
pub use naktam_syntax::{Diagnostic, Expr, ExprKind, Fields, Item, ItemKind, Mode, Pattern, Span};
use std::collections::BTreeMap;
pub mod objects;
pub use objects::{StoreInput, Stores};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub items: Vec<Item>,
    /// Source references in export records, resolved without wrapper definitions.
    pub export_refs: Vec<(Span, String)>,
    /// Canonical exported names of direct imports only, by module namespace.
    pub dictionary_imports: BTreeMap<String, std::collections::BTreeSet<String>>,
    pub types: BTreeMap<String, Expr>,
    pub constructors: BTreeMap<String, (String, usize)>,
    pub keys: Vec<String>,
    pub stores: Stores,
}

/// Implicit lambdas have no source node. Expose their binders to scope
/// walkers and pass the remaining expected type down to the body.
pub fn body_type<'a>(
    e: &Expr,
    mut ty: Option<&'a Expr>,
    mut bind: impl FnMut(&str),
) -> Option<&'a Expr> {
    // A written hidden lambda consumes exactly one binder, using its own name.
    if let Lambda(mode @ (Mode::Implicit | Mode::Evidence), ..) = &e.kind {
        return match ty.map(|t| &t.kind) {
            Some(Pi(m, _, _, rest)) if mode == m => Some(rest),
            _ => None,
        };
    }
    while let Some(Pi(Mode::Implicit | Mode::Evidence, n, _, rest)) = ty.map(|t| &t.kind) {
        bind(n);
        ty = Some(rest);
    }
    match (&e.kind, ty.map(|t| &t.kind)) {
        (Lambda(..) | Match(_), Some(Pi(Mode::Explicit, _, _, rest))) => Some(rest),
        (Block(..), _) => ty,
        _ => None,
    }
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

/// Hide internal prefixes on prelude instances and shadowing root bindings.
pub fn surface_name(name: &str) -> &str {
    match name {
        "#product.Fresh" => "Std.Record.Fresh",
        "#product.Row" => "Std.Record.Row",
        "#product.Cell" => "Std.Record.Cell",
        "#product.End" => "Std.Record.End",
        "#abi.both" => "independent",
        "#abi.compile" => "linuxX86_64",
        _ if name.starts_with("#sort.") || name.starts_with("#local.") => {
            name.rsplit('.').next().unwrap_or(name)
        }
        _ => name,
    }
}
