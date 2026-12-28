//! The linker concatenates file spans. Accept a moved item only when a single
//! offset translates *every* source location and the full linked items agree.
use super::*;
use naktam_syntax::LambdaBinder;

pub(super) fn offset(old: &Item, new: &Item) -> Option<isize> {
    if old == new {
        return Some(0);
    }
    let delta = new
        .name_span
        .start
        .checked_signed_diff(old.name_span.start)?;
    if delta == 0 {
        return None;
    }
    let mut item = old.clone();
    shift(&mut item.name_span, delta)?;
    match &mut item.kind {
        ItemKind::Def(_, x) | ItemKind::Signature(_, x) => expr(x, delta)?,
        ItemKind::Data(_, _, fields) => {
            for (_, x) in fields {
                expr(x, delta)?;
            }
        }
    }
    (&item == new).then_some(delta)
}

pub(super) fn shift(span: &mut Span, delta: isize) -> Option<()> {
    span.start = span.start.checked_add_signed(delta)?;
    span.end = span.end.checked_add_signed(delta)?;
    Some(())
}

fn pattern(p: &mut Pattern, d: isize) -> Option<()> {
    shift(&mut p.span, d)?;
    if let Some(s) = &mut p.rest {
        shift(s, d)?;
    }
    for arg in &mut p.args {
        pattern(arg, d)?;
    }
    for field in &mut p.fields {
        shift(&mut field.span, d)?;
        pattern(&mut field.pattern, d)?;
    }
    Some(())
}

fn expr(e: &mut Expr, d: isize) -> Option<()> {
    for s in [&mut e.span, &mut e.binder, &mut e.binding]
        .into_iter()
        .flatten()
    {
        shift(s, d)?;
    }
    match &mut e.kind {
        E::Var(_) | E::Text(_) | E::Num(_) | E::Hole => (),
        E::Concat(xs) | E::List(xs) => {
            for x in xs {
                expr(x, d)?;
            }
        }
        E::Lambda(_, pat, ty, body) => {
            if let LambdaBinder::Record(p) = pat {
                pattern(p, d)?;
            }
            if let Some(ty) = ty {
                expr(ty, d)?;
            }
            expr(body, d)?;
        }
        E::App(a, b) | E::Lookup(a, b) | E::Pi(_, _, a, b) => {
            expr(a, d)?;
            expr(b, d)?;
        }
        E::Match(arms) => {
            for (p, arm) in arms {
                pattern(p, d)?;
                expr(arm, d)?;
            }
        }
        E::Block(bindings, tail) => {
            for b in bindings {
                shift(&mut b.name_span, d)?;
                shift(&mut b.operator_span, d)?;
                shift(&mut b.span, d)?;
                if let Some(ty) = &mut b.annotation {
                    expr(ty, d)?;
                }
                expr(&mut b.value, d)?;
            }
            expr(tail, d)?;
        }
        E::Selection(_, x) | E::Field(x, _) => expr(x, d)?,
        E::Record(_, fields) => {
            for (_, x) in fields {
                expr(x, d)?;
            }
        }
    }
    Some(())
}
