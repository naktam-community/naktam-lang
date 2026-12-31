//! The linker concatenates file spans. Accept a moved item only when a single
//! offset translates *every* source location and the full linked items agree.
use super::*;
use naktam_syntax::LambdaBinder;

pub(crate) fn offset(old: &Item, new: &Item) -> Option<isize> {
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
    translate(&mut item, delta)?;
    (&item == new).then_some(delta)
}

pub(super) fn translate(item: &mut Item, delta: isize) -> Option<()> {
    checked(item, delta, &|_| true)
}

// Check every resolved name while comparing a relocated item, including
// constructor patterns and the pre-qualification spelling of open fields.
pub(super) fn checked(item: &mut Item, delta: isize, allowed: &dyn Fn(&str) -> bool) -> Option<()> {
    shift(&mut item.name_span, delta)?;
    match &mut item.kind {
        ItemKind::Def(_, x) | ItemKind::Signature(_, x) => expr(x, delta, allowed)?,
        ItemKind::Data(_, _, fields) => {
            for (_, x) in fields {
                expr(x, delta, allowed)?;
            }
        }
    }
    Some(())
}

pub(crate) fn shift(span: &mut Span, delta: isize) -> Option<()> {
    span.start = span.start.checked_add_signed(delta)?;
    span.end = span.end.checked_add_signed(delta)?;
    Some(())
}

fn pattern(p: &mut Pattern, d: isize, allowed: &dyn Fn(&str) -> bool) -> Option<()> {
    allowed(&p.name).then_some(())?;
    shift(&mut p.span, d)?;
    if let Some(s) = &mut p.rest {
        shift(s, d)?;
    }
    for arg in &mut p.args {
        pattern(arg, d, allowed)?;
    }
    for field in &mut p.fields {
        shift(&mut field.span, d)?;
        pattern(&mut field.pattern, d, allowed)?;
    }
    Some(())
}

fn expr(e: &mut Expr, d: isize, allowed: &dyn Fn(&str) -> bool) -> Option<()> {
    for s in [&mut e.span, &mut e.binder, &mut e.binding]
        .into_iter()
        .flatten()
    {
        shift(s, d)?;
    }
    if let Some(name) = &e.local_candidate {
        allowed(name).then_some(())?;
    }
    match &mut e.kind {
        E::Var(name) => allowed(name).then_some(())?,
        E::Text(_) | E::Num(_) | E::Hole => (),
        E::Concat(xs) | E::List(xs) => {
            for x in xs {
                expr(x, d, allowed)?;
            }
        }
        E::Lambda(_, pat, ty, body) => {
            if let LambdaBinder::Record(p) = pat {
                pattern(p, d, allowed)?;
            }
            if let Some(ty) = ty {
                expr(ty, d, allowed)?;
            }
            expr(body, d, allowed)?;
        }
        E::App(a, b) | E::Lookup(a, b) | E::Pi(_, _, a, b) => {
            expr(a, d, allowed)?;
            expr(b, d, allowed)?;
        }
        E::Match(arms) => {
            for (p, arm) in arms {
                pattern(p, d, allowed)?;
                expr(arm, d, allowed)?;
            }
        }
        E::Block(bindings, tail) => {
            for b in bindings {
                shift(&mut b.name_span, d)?;
                shift(&mut b.operator_span, d)?;
                shift(&mut b.span, d)?;
                if let Some(ty) = &mut b.annotation {
                    expr(ty, d, allowed)?;
                }
                expr(&mut b.value, d, allowed)?;
            }
            expr(tail, d, allowed)?;
        }
        E::Selection(_, x) | E::Field(x, _) => expr(x, d, allowed)?,
        E::Record(_, fields) => {
            for (_, x) in fields {
                expr(x, d, allowed)?;
            }
        }
    }
    Some(())
}
