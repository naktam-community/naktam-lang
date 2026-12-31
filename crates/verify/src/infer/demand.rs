//! Delay the full simplification of a known application goal. Check all the
//! arguments first, and only force the goal if inference, rendering or
//! conversion actually needs it. Never delay implicit introduction.
use super::*;
use std::cell::OnceCell;
mod closures;

pub(super) struct Goal<'a> {
    pub original: &'a Term,
    ready: OnceCell<Term>,
    direct: bool,
}

impl<'a> Goal<'a> {
    pub fn new(s: &Checker, e: &Expr, t: &'a Term) -> Self {
        let ready = if matches!(t, Pi(..))
            || (s.is_evidence(e) && (s.interface_key(t).is_some() || s.predicate(t)))
            || s.constructor_application(t)
            || (matches!(e.kind, E::Var(_) | E::App(..) | E::Block(..))
                && s.constructor_parts(t).is_some())
        {
            // Keep visible binders and higher-kinded constructors intact.
            OnceCell::from(s.zonk(t))
        } else if !s.builtin
            && matches!(e.kind, E::Var(_) | E::App(..))
            && matches!(&spine(e).0.kind, E::Var(n) if s.find(n).is_some())
            && (!t.metas() || !s.zonk(t).metas())
            && visible(s, t)
        {
            OnceCell::new()
        } else {
            OnceCell::from(s.simplify(t))
        };
        // Only compare direct applications and lambda telescopes this way.
        // In particular, keep the original unification and fresh-ID effects
        // at the boundary of blocks and matches with their own lexical scope.
        let direct = matches!(e.kind, E::Var(_) | E::App(..) | E::Lambda(..));
        Self {
            original: t,
            ready,
            direct,
        }
    }

    pub fn shape(&self) -> &Term {
        self.ready.get().unwrap_or(self.original)
    }

    pub fn force(&self, s: &Checker) -> &Term {
        self.ready.get_or_init(|| s.simplify(self.original))
    }

    pub fn agrees(&self, s: &Checker, got: &Term) -> bool {
        if self.original == got {
            return true;
        }
        if !self.direct
            || s.builtin
            || !matches!((got, self.original), (Pi(..), Pi(..)) | (App(..), App(..)))
        {
            return false;
        }
        // Later arguments may have solved earlier parameters. Substitute only
        // known solutions; leave genuinely open constraints to unification.
        let resolved = got.metas().then(|| s.zonk(got));
        let target = self.original.metas().then(|| s.zonk(self.original));
        closures::convert(
            Some(s),
            resolved.as_ref().unwrap_or(got),
            target.as_ref().unwrap_or(self.original),
        )
    }
}

fn visible(s: &Checker, t: &Term) -> bool {
    matches!(
        t.named().0,
        "=" | "Nat" | "Text" | "Bool" | "Type" | "Prop" | "List"
    ) || closures::visible(s, t, false)
}

pub(super) fn no_hidden(s: &Checker, t: &Term) -> bool {
    !s.builtin && closures::visible(s, t, true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn conversion_opens_different_heads_without_normalizing_the_shared_family() {
        let mut s = Checker::default();
        let expr: Expr = E::Var("proof".into()).into();
        let x = Local(7, "x".into());
        let pair = |v: Term| call("Family", [v.clone(), v]);
        s.define("Diagonal".into(), Lam(7, "x".into(), Box::new(pair(x))));
        let want = pair(c("arg"));
        let got = c("Diagonal").app(Meta(22));
        s.global("proof", got.clone(), None);
        s.solutions.insert(22, c("arg"));
        let goal = Goal::new(&s, &expr, &want);
        assert!(goal.agrees(&s, &got));
        assert!(!goal.agrees(&s, &c("Diagonal").app(c("wrong"))));
        assert!(!goal.agrees(&s, &c("Diagonal").app(Meta(23))));
        assert!(!goal.agrees(&s, &c("Diagonal").app(Certificate(23))));
    }

    #[test]
    fn solved_parameters_can_agree_without_forcing_the_family() {
        let mut s = Checker::default();
        let expr: Expr = E::Var("proof".into()).into();
        let family = |ty| call("=", [ty, c("left"), c("right")]);
        let want = family(c("Nat"));
        let got = family(Meta(17));
        s.global("proof", got.clone(), None);
        let goal = Goal::new(&s, &expr, &want);
        assert!(!goal.agrees(&s, &got));
        s.solutions.insert(17, c("Bool"));
        assert!(!goal.agrees(&s, &got));
        s.solutions.insert(17, c("Nat"));
        assert!(goal.agrees(&s, &got));
        assert!(goal.ready.get().is_none());
    }

    #[test]
    fn a_known_result_can_leave_its_goal_suspended_but_hidden_introduction_cannot() {
        let mut checker = Checker::default();
        let ty = call("=", [c("Nat"), c("large"), c("large")]);
        checker.global("target", ty.clone(), None);
        let expr: Expr = E::Var("target".into()).into();
        let goal = Goal::new(&checker, &expr, &ty);
        assert!(goal.agrees(&checker, &ty));
        assert!(goal.ready.get().is_none());
        assert!(std::ptr::eq(goal.force(&checker), goal.force(&checker)));
        checker.define(
            "Hidden".into(),
            Pi(
                Mode::Implicit,
                1,
                "a".into(),
                Box::new(c("Type")),
                Box::new(c("Nat")),
            ),
        );
        let hidden = c("Hidden");
        let goal = Goal::new(&checker, &expr, &hidden);
        assert!(matches!(goal.shape(), Pi(Mode::Implicit, ..)));
    }
}
