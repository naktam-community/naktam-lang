//! Positive elaboration probes, not a replay engine. Share borrowed subtrees
//! and environment tails instead of substituting into copied bodies. The
//! whole arena is scoped to a single question. `None` always means fall back.
use super::*;

// Pointers are only into immutable terms. Frame indices stay valid across
// arena growth; following a capture never refers to a subsequent shadowing.
#[derive(Clone, Copy)]
struct Closure<'a> {
    term: &'a Term,
    scope: Option<usize>,
}

impl<'a> Closure<'a> {
    fn root(term: &'a Term) -> Self {
        Self { term, scope: None }
    }
    fn child(self, term: &'a Term) -> Self {
        Self { term, ..self }
    }
}

#[derive(Clone, Copy)]
enum Head<'a> {
    Term(Closure<'a>),
    // A distinct namespace from every source local, even ID zero.
    Rigid(usize),
}

#[derive(Clone)]
struct Value<'a> {
    head: Head<'a>,
    // Pending arguments in reverse application order.
    args: Vec<Closure<'a>>,
}

struct Frame<'a> {
    id: Id,
    parent: Option<usize>,
    value: Head<'a>,
    forced: Option<Value<'a>>,
}

struct Machine<'a> {
    frames: Vec<Frame<'a>>,
    env: Option<&'a Checker>,
    remaining: usize,
    #[cfg(test)]
    hits: usize,
}

impl<'a> Machine<'a> {
    fn new() -> Self {
        Self {
            frames: Vec::new(),
            env: None,
            remaining: 4096,
            #[cfg(test)]
            hits: 0,
        }
    }

    // This bounds speculative work and retained spine slots, not kernel fuel.
    fn charge(&mut self, cost: usize) -> Option<()> {
        self.remaining = self.remaining.checked_sub(cost)?;
        Some(())
    }

    fn bind(&mut self, body: Closure<'a>, id: Id, value: Head<'a>) -> Option<Closure<'a>> {
        if id == 0 {
            return Some(body);
        }
        self.charge(1)?;
        let index = self.frames.len();
        self.frames.push(Frame {
            id,
            parent: body.scope,
            value,
            forced: None,
        });
        Some(Closure {
            term: body.term,
            scope: Some(index),
        })
    }

    // Shape follows aliases to the first binder. Conversion initially stops at
    // every name and only opens definitions at a head mismatch.
    fn head(
        &mut self,
        mut focus: Closure<'a>,
        mut args: Vec<Closure<'a>>,
        aliases: Option<&'a Checker>,
    ) -> Option<Value<'a>> {
        let mut remember = None;
        let mut reductions = 0;
        let head = 'eval: loop {
            self.charge(1)?;
            if reductions >= 96 {
                return None;
            }
            match focus.term {
                App(f, xs) if !xs.is_empty() => {
                    self.charge(xs.len())?;
                    args.extend(xs.iter().rev().map(|x| focus.child(x)));
                    focus = focus.child(f);
                }
                Local(id, _) if *id != 0 => {
                    let mut scope = focus.scope;
                    while let Some(i) = scope {
                        self.charge(1)?;
                        let frame = &self.frames[i];
                        if frame.id != *id {
                            scope = frame.parent;
                            continue;
                        }
                        if args.is_empty() {
                            if let Some(value) = &frame.forced {
                                self.remaining = self.remaining.checked_sub(value.args.len())?;
                                #[cfg(test)]
                                {
                                    self.hits += 1;
                                }
                                return Some(value.clone());
                            }
                            remember.get_or_insert(i);
                        }
                        match frame.value {
                            Head::Term(t) => {
                                focus = t;
                                continue 'eval;
                            }
                            rigid => break 'eval rigid,
                        }
                    }
                    break Head::Term(focus);
                }
                Lam(i, _, body) if !args.is_empty() => {
                    reductions += 1;
                    focus = self.bind(focus.child(body), *i, Head::Term(args.pop()?))?;
                }
                Const(n) if aliases.is_some() => {
                    let s = aliases?;
                    if n == naktam_core::compact::ZERO
                        || s.integer(n).is_some()
                        || s.list_operations.contains_key(n)
                    {
                        return None;
                    }
                    let Some(body) = Bodies::new(s).get(n) else {
                        break Head::Term(focus);
                    };
                    reductions += 1;
                    // A global is closed at its declaration, never captured
                    // by a local binder that happens to use the same ID.
                    focus = Closure::root(body);
                }
                Meta(_) | Certificate(_) | Case(..) | Local(..) | App(..) => return None,
                _ => break Head::Term(focus),
            }
        };
        let result = Value { head, args };
        if let Some(i) = remember {
            self.charge(result.args.len())?;
            self.frames[i].forced = Some(result.clone());
        }
        Some(result)
    }

    fn same(&mut self, a: Closure<'a>, b: Closure<'a>, depth: usize) -> Option<()> {
        if depth >= 96 {
            return None;
        }
        self.charge(1)?;
        if a.scope == b.scope && a.term == b.term {
            return Some(());
        }
        let mut left = self.head(a, vec![], None)?;
        let mut right = self.head(b, vec![], None)?;
        for _ in depth..96 {
            if let (Head::Term(x), Head::Term(y)) = (left.head, right.head)
                && matches!((x.term, y.term), (Const(i), Const(j)) if i == j)
            {
                break;
            }
            let l = self.body(&left);
            let r = self.body(&right);
            if l.is_none() && r.is_none() {
                break;
            }
            if let Some(body) = l {
                left = self.head(Closure::root(body), left.args, None)?;
            }
            if let Some(body) = r {
                right = self.head(Closure::root(body), right.args, None)?;
            }
        }
        if left.args.len() != right.args.len() {
            return None;
        }
        match (left.head, right.head) {
            (Head::Rigid(i), Head::Rigid(j)) if i == j => (),
            (Head::Term(x), Head::Term(y)) => match (x.term, y.term) {
                (Const(a), Const(b)) | (Text(a), Text(b)) if a == b => (),
                (Local(i, _), Local(j, _)) if i == j => (),
                (Nat(i), Nat(j)) if i == j => (),
                (List(xs), List(ys)) if xs.len() == ys.len() => {
                    for (l, r) in xs.iter().zip(ys) {
                        self.same(x.child(l), y.child(r), depth + 1)?;
                    }
                }
                (Pi(m, i, _, a, b), Pi(n, j, _, u, v)) if m == n => {
                    self.same(x.child(a), y.child(u), depth + 1)?;
                    self.under(x.child(b), *i, y.child(v), *j, depth + 1)?;
                }
                (Lam(i, _, a), Lam(j, _, b)) => {
                    self.under(x.child(a), *i, y.child(b), *j, depth + 1)?
                }
                // Check annotations themselves rather than silently erase them.
                (Ann(a, t), Ann(b, u)) => {
                    self.same(x.child(a), y.child(b), depth + 1)?;
                    self.same(x.child(t), y.child(u), depth + 1)?;
                }
                _ => return None,
            },
            _ => return None,
        }
        for (l, r) in left.args.into_iter().zip(right.args) {
            self.same(l, r, depth + 1)?;
        }
        Some(())
    }

    // Open ordinary functions and applied partial specializations, never
    // chase bare value aliases. Those may be cached literal manifests or
    // computed endpoints requiring the usual bounded evidence diagnostics.
    fn body(&self, value: &Value<'a>) -> Option<&'a Term> {
        let s = self.env?;
        let Head::Term(Closure { term: Const(n), .. }) = value.head else {
            return None;
        };
        if n.starts_with('#')
            || s.integer(n).is_some()
            || s.list_operations.contains_key(n)
            || s.recursor_layout(n).is_some()
        {
            return None;
        }
        Bodies::new(s)
            .get(n)
            .filter(|t| matches!(t, Lam(..)) || !value.args.is_empty())
    }

    fn under(&mut self, a: Closure<'a>, i: Id, b: Closure<'a>, j: Id, depth: usize) -> Option<()> {
        let rigid = Head::Rigid(self.frames.len());
        let left = self.bind(a, i, rigid)?;
        let right = self.bind(b, j, rigid)?;
        self.same(left, right, depth)
    }
}

pub(super) fn convert(env: Option<&Checker>, a: &Term, b: &Term) -> bool {
    let unresolved = |t: &Term| t.any(&|x| matches!(x, Meta(_) | Certificate(_) | Case(..)));
    !unresolved(a)
        && !unresolved(b)
        && Machine {
            env,
            ..Machine::new()
        }
        .same(Closure::root(a), Closure::root(b), 0)
        .is_some()
}

// For checking an expected goal be conservative about eliminators and other
// computed types. For just exposing aliases, a neutral name already suffices.
pub(super) fn visible(s: &Checker, t: &Term, alias_only: bool) -> bool {
    let Some(value) = Machine::new().head(Closure::root(t), vec![], Some(s)) else {
        return false;
    };
    let Head::Term(head) = value.head else {
        return false;
    };
    match head.term {
        Pi(Mode::Explicit, ..) => value.args.is_empty(),
        Const(_) | Local(..) => alias_only,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn congruent(a: &Term, b: &Term) -> bool {
        convert(None, a, b)
    }
    fn var(i: Id) -> Term {
        Local(i, format!("v{i}"))
    }
    fn lam(i: Id, t: Term) -> Term {
        Lam(i, format!("v{i}"), Box::new(t))
    }

    #[test]
    fn delta_preserves_partial_spines_captures_and_opaque_values() {
        let mut s = Checker::default();
        s.define("pair".into(), lam(1, lam(2, call("F", [var(1), var(2)]))));
        s.define("partial".into(), c("pair").app(c("a")));
        let actual = lam(2, c("partial").app(var(2)));
        let expected = lam(3, call("F", [c("a"), var(3)]));
        assert!(convert(Some(&s), &actual, &expected));
        assert!(s.defeq(&actual, &expected));
        assert!(!convert(
            Some(&s),
            &actual,
            &lam(3, call("F", [var(3), c("a")]))
        ));
        s.define("value".into(), c("a"));
        assert!(!convert(Some(&s), &c("value"), &c("a")));
        s.define("loop".into(), lam(1, c("loop").app(var(1))));
        assert!(!convert(Some(&s), &c("loop").app(c("a")), &c("a")));
    }

    #[test]
    fn delayed_arguments_share_head_results_without_capturing_free_locals() {
        let arg = lam(4, var(4)).app(var(2));
        let duplicated = lam(1, lam(2, call("f", [var(1), var(1), var(2)]))).app(arg);
        let expected = lam(3, call("f", [var(2), var(2), var(3)]));
        let captured = lam(3, call("f", [var(3), var(3), var(3)]));
        let mut machine = Machine::new();
        assert!(
            machine
                .same(Closure::root(&duplicated), Closure::root(&expected), 0)
                .is_some()
        );
        assert_eq!(machine.hits, 1);
        assert!(!congruent(&duplicated, &captured));
        assert!(!congruent(&var(2), &var(3)));
        assert!(congruent(&lam(2, lam(2, var(2))), &lam(3, lam(4, var(4)))));
        assert!(!congruent(&lam(2, lam(2, var(2))), &lam(3, lam(4, var(3)))));
    }

    #[test]
    fn products_bind_only_in_the_range_and_stuck_work_falls_back() {
        let pi = |mode, id, domain| Pi(mode, id, "x".into(), Box::new(domain), Box::new(var(id)));
        let a = pi(Mode::Explicit, 1, var(1));
        assert!(congruent(&a, &pi(Mode::Explicit, 2, var(1))));
        assert!(!congruent(&a, &pi(Mode::Explicit, 2, var(2))));
        assert!(!congruent(&a, &pi(Mode::Evidence, 2, var(1))));
        let discard = lam(1, c("Nat"));
        assert!(!congruent(&discard.clone().app(Meta(2)), &c("Nat")));
        assert!(congruent(&discard.app(c("unused")), &c("Nat")));
        let self_app = lam(3, var(3).app(var(3)));
        assert!(!congruent(&self_app.clone().app(self_app), &c("Nat")));
        let mut machine = Machine::new();
        machine.remaining = 1;
        assert!(
            machine
                .same(Closure::root(&a), Closure::root(&a), 0)
                .is_some()
        );
        assert!(
            machine
                .same(Closure::root(&a), Closure::root(&a), 0)
                .is_none()
        );
    }

    #[test]
    fn shape_probe_does_not_force_the_domain_or_hide_an_implicit_binder() {
        let mut s = Checker::default();
        let ty = |mode| {
            lam(
                1,
                Pi(mode, 2, "a".into(), Box::new(var(1)), Box::new(var(2))),
            )
        };
        s.define("Named".into(), ty(Mode::Explicit));
        s.define("Hidden".into(), ty(Mode::Implicit));
        let bad = lam(3, var(3).app(var(3)));
        let arg = bad.clone().app(bad);
        assert!(visible(&s, &c("Named").app(arg.clone()), false));
        assert!(!visible(&s, &c("Hidden").app(arg), true));
        // Type computation through a neutral eliminator is never guessed.
        assert!(!visible(&s, &c("recNat").app(var(4)), false));
    }
}
