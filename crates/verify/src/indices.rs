//! Shared, read-only index rules. No inference variables are created here.
//! A missing view is a proof of disjointness; an incompatible view is not.
use super::*;

// The only variables one may determine by inversion are fresh constructor
// implicits and fresh representatives of refinable indices. Their bindings
// point strictly backwards in the telescope, so one reverse pass suffices.
#[derive(Default)]
struct Indices {
    slots: BTreeSet<Id>,
    assigned: BTreeMap<Id, Term>,
}
impl Indices {
    fn slot(&mut self, id: Id) -> Term {
        self.slots.insert(id);
        Local(id, format!("_{id}"))
    }
    fn flexible(&self, t: &Term) -> Option<Id> {
        match t {
            Local(i, _) if self.slots.contains(i) => Some(*i),
            _ => None,
        }
    }
    fn apply(&self, env: &Checker, t: &Term) -> Term {
        self.assigned
            .iter()
            .rev()
            .fold(t.clone(), |v, (i, x)| env.subst(&v, *i, x))
    }
    // Only invert injective heads. For example n - 1 = k - 1 does not
    // imply n = k for truncated subtraction, even if n := k would unify.
    fn invert(&mut self, env: &Checker, a: &Term, b: &Term) -> bool {
        let a = env.nf(&self.apply(env, a));
        let b = env.nf(&self.apply(env, b));
        if env.defeq(&a, &b) {
            return true;
        }
        let (left, right) = (self.flexible(&a), self.flexible(&b));
        if let Some(id) = left.max(right) {
            let rhs = if left == Some(id) { b } else { a };
            if !rhs.scoped(id) {
                return false;
            }
            self.assigned.insert(id, rhs);
            return true;
        }
        if let (Nat(n), t) | (t, Nat(n)) = (&a, &b) {
            return matches!(env.offset(t), Some((x, k)) if n >= k && self.invert(env, x, &Nat(n-k)));
        }
        if let (Some((x, k)), Some((y, l))) = (env.offset(&a), env.offset(&b))
            && k == l
        {
            return self.invert(env, x, y);
        }
        match (a.named(), b.named()) {
            ((f, xs), (g, ys))
                if f == g
                    && xs.len() == ys.len()
                    && (env.families.contains_key(f)
                        || env.constructor_slots(f).is_some()
                        || f == "KnownMap") =>
            {
                xs.iter().zip(ys).all(|(x, y)| self.invert(env, x, y))
            }
            _ => false,
        }
    }
}

// One entry per constructor argument, in application order. Only explicit
// fields consume source patterns; every slot occurs in the executable tree.
pub(super) enum Argument {
    Explicit(Id),
    Bind(Term),
    Forced(Term),
}

pub(super) struct View {
    pub fields: Vec<(Argument, Term)>,
    pub compatible: bool,
    pub refinements: Vec<(Id, Term)>,
}

impl Checker {
    // Explicit fields are opened at fresh slots before checking any child.
    // Instantiate later domains and refinements with the actual patterns.
    pub(super) fn specialize(&self, t: Term, fields: &[(Id, Term)]) -> Term {
        fields.iter().fold(t, |t, (id, x)| self.subst(&t, *id, x))
    }

    // Only a provable constructor/index clash removes a coverage obligation. A
    // failed unification on a neutral index is not evidence of impossibility.
    fn disjoint(&self, a: &Term, b: &Term) -> bool {
        match (a, b) {
            (Nat(x), Nat(y)) => x != y,
            (Nat(x), y) | (y, Nat(x)) => self.offset(y).is_some_and(|(_, k)| x < k),
            (Text(x), Text(y)) => x != y,
            _ => {
                let (f, xs) = a.named();
                let (g, ys) = b.named();
                if self.constructor_slots(f).is_some()
                    && self.constructor_slots(g).is_some()
                    && f != g
                {
                    return true;
                }
                f == g
                    && self.families.contains_key(f)
                    && xs.iter().zip(ys).any(|(x, y)| self.disjoint(x, y))
            }
        }
    }
    // A view may allocate rigid locals, but has no mutable access to the
    // elaborator's metas, solutions or scopes. In particular a failed view
    // cannot constrain the scrutinee for the next arm.
    pub(super) fn view(&self, ctor: &str, domain: &Term) -> Option<View> {
        let mut ty = self.nf(&self.globals[ctor].ty);
        let mut telescope = vec![];
        let mut equations = Indices::default();
        while let Pi(mode, id, n, a, b) = ty {
            let i = self.id();
            let x = if mode == Mode::Explicit {
                Local(i, n)
            } else {
                equations.slot(i)
            };
            ty = self.subst(&b, id, &x);
            telescope.push((i, x, *a));
        }
        // Only a clash in the original types can remove an obligation from
        // coverage. Inversion below may fail on merely neutral expressions.
        if self.disjoint(&self.nf(&ty), domain) {
            return None;
        }
        // Refine an outer index only through a fresh representative shared
        // by *all* of its occurrences. No substitution changes an outer local.
        let mut target = domain.clone();
        let mut refined = BTreeMap::new();
        for (lhs, rhs) in ty.named().1.iter().zip(domain.named().1) {
            if let Local(i, _) = rhs
                && equations.flexible(lhs).is_none()
                && !lhs.any(&|v| v == rhs)
                && !refined.contains_key(i)
            {
                let slot = self.id();
                target = self.subst(&target, *i, &equations.slot(slot));
                refined.insert(*i, slot);
            }
        }
        let compatible = equations.invert(self, &ty, &target);
        if !compatible {
            // Still include this branch in coverage, but do not specialize
            // any nested field using a partially solved set of equations.
            equations.assigned.clear();
        }
        let fields = telescope
            .into_iter()
            .map(|(id, x, domain)| {
                let arg = if let Some(forced) = equations.assigned.get(&id) {
                    Argument::Forced(equations.apply(self, forced))
                } else if equations.slots.contains(&id) {
                    Argument::Bind(x)
                } else {
                    Argument::Explicit(id)
                };
                (arg, self.nf(&equations.apply(self, &domain)))
            })
            .collect();
        let refinements = refined
            .into_iter()
            .filter_map(|(id, slot)| {
                let value = equations.assigned.get(&slot)?;
                let value = equations.apply(self, value);
                (!value.metas() && !value.any(&|t| matches!(t, Local(j, _) if *j == id)))
                    .then_some((id, value))
            })
            .collect();
        Some(View {
            fields,
            compatible,
            refinements,
        })
    }
    // Check the same lowered patterns that selection will execute. Hidden
    // positions are validated wildcards, never a new column to split on.
    pub(super) fn covered(&self, domain: &Term, arms: &[(Pattern, Term)]) -> bool {
        let rows = arms.iter().map(|(p, _)| vec![Some(p)]).collect();
        self.cover_matrix(&[&self.nf(domain)], rows, &mut 10000)
    }

    fn cover_matrix(
        &self,
        types: &[&Term],
        rows: Vec<Vec<Option<&Pattern>>>,
        budget: &mut usize,
    ) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        if rows.is_empty() {
            return false;
        }
        if rows
            .iter()
            .any(|r| r.iter().all(|p| p.is_none_or(|p| !p.constructor)))
        {
            return true;
        }
        let Some(col) =
            (0..types.len()).find(|&j| rows.iter().any(|r| r[j].is_some_and(|p| p.constructor)))
        else {
            return false;
        };
        let Some(cs) = self.family_branches(types[col].named().0) else {
            return false;
        };
        for k in cs {
            let Some(view) = self.view(k, types[col]) else {
                continue;
            };
            let mut subtypes = types.to_vec();
            subtypes.remove(col);
            let width = view.fields.len();
            subtypes.extend(view.fields.iter().map(|(_, a)| a));
            let mut specialized = vec![];
            for row in &rows {
                let mut r = row.clone();
                if let Some(p) = r.remove(col).filter(|p| p.constructor) {
                    if p.name != *k {
                        continue;
                    }
                    if p.args.len() != width {
                        return false;
                    }
                    r.extend(p.args.iter().map(Some));
                } else {
                    r.extend(vec![None; width]);
                }
                specialized.push(r);
            }
            if !self.cover_matrix(&subtypes, specialized, budget) {
                return false;
            }
        }
        true
    }
}
