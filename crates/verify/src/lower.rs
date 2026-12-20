//! Elaboration only. A successful translation must be checked without the
//! function in scope. Unsupported shapes retain the original checked match.
use super::*;
use inductive::{Slot, lambdas};

mod history;
mod proofs;
mod transport;
use history::{History, Recursion};
use transport::{Facts, Transport};

// A row keeps its pattern slots in executable (depth-first) order. Splitting
// a field replaces just that slot, so hidden binders still line up with the
// original branch lambdas, even when an earlier row tested another field.
#[derive(Clone)]
struct Column {
    value: Term,
    ty: Term,
}

// Open the same telescope for matrix handlers and for the selectors
// appearing in a dependent history type. Children index the unfiltered
// field list, including implicit fields but excluding uniform parameters.
struct Handler {
    fields: Vec<Column>,
    children: Vec<usize>,
    node: Column,
}

impl Handler {
    fn open(env: &Checker, ctor: &str, params: &[Term]) -> Option<Self> {
        let mut ty = env.globals[ctor].ty.clone();
        let mut built = c(ctor);
        let mut fields = vec![];
        let mut children = vec![];
        for (j, slot) in env.constructors[ctor].iter().enumerate() {
            let Pi(_, i, _, a, b) = ty else { return None };
            let value = params.get(j).cloned().unwrap_or_else(|| env.var());
            ty = env.subst(&b, i, &value);
            built = built.app(value.clone());
            if j >= params.len() {
                if *slot == Slot::Child {
                    children.push(fields.len());
                }
                fields.push(Column { value, ty: *a });
            }
        }
        Some(Self {
            fields,
            children,
            node: Column { value: built, ty },
        })
    }
}

#[derive(Clone)]
struct Arm<'a> {
    slots: Vec<(&'a Pattern, Column)>,
    branch: &'a Term,
}

// Bound the entire translation, including inner matching lambdas. Some
// index refinements require transport that a constant motive cannot supply.
// In those cases try the candidate before replacing the original term.
struct Plan {
    budget: usize,
    probe: bool,
}

impl Plan {
    fn new() -> Self {
        Self {
            budget: 10000,
            probe: false,
        }
    }
}

struct Matrix<'a> {
    env: &'a Checker,
    kind: Elimination,
    calls: &'a Recursion,
    changing: &'a [(usize, Term)],
    trailing: &'a [Term],
    indices: &'a [Term],
    plan: &'a mut Plan,
}

impl Matrix<'_> {
    fn decide(
        &mut self,
        rows: &[Arm<'_>],
        goal: &Term,
        ih: &[Column],
        facts: &Facts,
    ) -> Option<Term> {
        let first = rows.first()?;
        // Never pick a test from a later row. On a neutral field an earlier
        // alternative must stay stuck, not fall through to a wildcard.
        if let Some((_, column)) = first.slots.iter().find(|(p, _)| p.constructor) {
            return self.split(rows, column, goal, Some(ih), facts);
        }
        let mut rhs = first.branch;
        let mut bindings = vec![];
        for (pat, column) in &first.slots {
            if pat.name == "_" {
                continue; // forced implicit, not a branch binder
            }
            let Lam(i, _, body) = rhs else { return None };
            bindings.push((*i, column.value.clone()));
            rhs = body;
        }
        for arg in self.trailing {
            let Lam(i, _, body) = rhs else { return None };
            bindings.push((*i, arg.clone()));
            rhs = body;
        }
        let rhs = if self.calls.paths_empty() {
            rhs.clone()
        } else {
            self.calls.replace(rhs, self.changing, ih)
        };
        let rhs = self.env.specialize(rhs, &bindings);
        let rhs = lambdas(self.changing.iter().map(|(_, x)| x.clone()), rhs);
        Some(self.env.lower_inner(rhs, goal, self.kind, self.plan))
    }

    fn split(
        &mut self,
        rows: &[Arm<'_>],
        column: &Column,
        goal: &Term,
        outer_ih: Option<&[Column]>,
        facts: &Facts,
    ) -> Option<Term> {
        let root = outer_ih.is_none();
        let env = self.env;
        let Local(id, _) = column.value else {
            return None;
        };
        let (family, args) = column.ty.named();
        let rec = self.kind.name(family);
        let layout = env.recursors.get(&rec)?;
        let (params, indices) = args.split_at_checked(layout.parameters())?;
        if indices.len() != layout.indices {
            return None;
        }
        // When splitting a child D n, its history may depend on both n
        // and the child. Abstract n too, without rebinding its outer ID.
        let nested_index = !root
            && !indices.is_empty()
            && !self.calls.history.is_empty()
            && indices
                .iter()
                .enumerate()
                .all(|(j, x)| matches!(x, Local(..)) && !indices[..j].contains(x));
        let generalized = root && indices == self.indices;
        let motive_indices = if generalized {
            indices.to_vec()
        } else {
            // A constant motive can forget an index, but cannot invent a
            // missing branch or transport a result along a refined equality.
            if !nested_index && !indices.is_empty() && goal.free(id) {
                return None;
            }
            self.plan.probe |= !indices.is_empty() || goal.free(id);
            indices.iter().map(|_| env.var()).collect()
        };
        let transport = if !generalized && !nested_index && !indices.is_empty() {
            Transport::new(env, family, params, indices, self.kind, facts)
        } else {
            None
        };
        let x = env.var();
        let history = if root {
            self.calls.history.result(env, column, goal, self.plan)?
        } else {
            goal.clone()
        };
        let proof_table = root && self.calls.history.erased(self.kind);
        let mut result = if proof_table {
            self.plan.probe = true;
            History::proposition(env, history.clone())
        } else {
            history.clone()
        };
        // For Mk : (b : Bool) -> T b -> D, splitting b must specialize
        // the payload too. Abstract the dependent suffix into the motive,
        // then apply the selected function to the original fields. Include
        // transitive dependencies, in their original telescope order.
        let mut lifted = vec![];
        let mut varying = vec![id];
        let mut abstraction = vec![];
        if nested_index {
            for (index, fresh) in indices.iter().zip(&motive_indices) {
                let Local(i, _) = index else { return None };
                varying.push(*i);
                abstraction.push((*i, fresh.clone()));
            }
        }
        for field in rows
            .first()?
            .slots
            .iter()
            .map(|(_, f)| f)
            .chain(outer_ih.unwrap_or_default())
        {
            if field.value != column.value && varying.iter().any(|i| field.ty.free(*i)) {
                self.plan.probe = true;
                let Local(i, _) = field.value else {
                    return None;
                };
                varying.push(i);
                lifted.push((i, field, env.id()));
            }
        }
        if let Some(step) = &transport {
            result = step.motive(&motive_indices, result);
        }
        for (i, field, fresh) in lifted.iter().rev() {
            let tail = env.subst(&result, *i, &Local(*fresh, String::new()));
            result = Pi(
                Mode::Explicit,
                *fresh,
                String::new(),
                Box::new(field.ty.clone()),
                Box::new(tail),
            );
        }
        let mut term = call(&rec, params.iter().cloned());
        if self.kind == Elimination::Family {
            if result != c("Type") {
                return None;
            }
        } else {
            let motive = lambdas(
                motive_indices.into_iter().chain([x.clone()]),
                env.specialize(env.subst(&result, id, &x), &abstraction),
            );
            term = term.app(motive);
        }
        for (ctor, _) in &layout.branches {
            self.plan.budget = self.plan.budget.checked_sub(rows.len())?;
            let handler = Handler::open(env, ctor, params)?;
            let fields = &handler.fields;
            let built = &handler.node.value;
            let ty = &handler.node.ty;
            let ih: Vec<_> = handler.children.iter().map(|_| env.var()).collect();
            let specialize = |ty: &Term, child: &Column| {
                let mut ty = env.subst(ty, id, &child.value);
                if generalized || nested_index {
                    let (_, actual) = child.ty.named();
                    for (index, value) in indices.iter().zip(actual.iter().skip(params.len())) {
                        if let Local(i, _) = index {
                            ty = env.subst(&ty, *i, value);
                        }
                    }
                }
                ty
            };
            let mut specialized = vec![];
            for row in rows {
                let mut row = row.clone();
                if let Some(pos) = row
                    .slots
                    .iter()
                    .position(|(_, col)| col.value == column.value)
                {
                    let (pat, _) = row.slots[pos];
                    if pat.constructor {
                        if pat.name != *ctor {
                            continue;
                        }
                        if pat.args.len() != fields.len() + params.len() {
                            return None;
                        }
                        row.slots.splice(
                            pos..=pos,
                            pat.args[params.len()..].iter().zip(fields.iter().cloned()),
                        );
                    } else {
                        // A later catch-all can use the entire matched value.
                        row.slots[pos].1.value = built.clone();
                    }
                }
                if !root {
                    for (_, field) in &mut row.slots {
                        field.ty = specialize(&field.ty, &handler.node);
                        field.value = env.subst(&field.value, id, built);
                    }
                }
                specialized.push(row);
            }
            // Move the original hypotheses through nested tests; the
            // nested recursor's *own* hypotheses have a different motive.
            let hypotheses: Vec<_> = match outer_ih {
                Some(outer) => outer
                    .iter()
                    .map(|h| Column {
                        value: h.value.clone(),
                        ty: specialize(&h.ty, &handler.node),
                    })
                    .collect(),
                None => handler
                    .children
                    .iter()
                    .zip(&ih)
                    .map(|(j, value)| Column {
                        value: value.clone(),
                        ty: specialize(&history, &fields[*j]),
                    })
                    .collect(),
            };
            let target = specialize(goal, &handler.node);
            let mut decide = |facts: &Facts| self.decide(&specialized, &target, &hypotheses, facts);
            let branch = if let Some(step) = &transport {
                step.handler(
                    env,
                    ty.named().1.get(params.len()..)?,
                    &target,
                    facts,
                    decide,
                )?
            } else {
                decide(facts)?
            };
            let mut body = specialize(&branch, &handler.node);
            for (i, _, fresh) in lifted.iter().rev() {
                let inner = env.subst(&body, *i, &Local(*fresh, String::new()));
                body = Lam(*fresh, String::new(), Box::new(inner));
            }
            if root {
                body = self.calls.history.pack(env, body, &ih);
            }
            body = if proof_table {
                History::introduce(env, body, ih)
            } else {
                lambdas(ih.into_iter(), body)
            };
            let binders = handler.fields.into_iter().map(|f| f.value);
            term = term.app(lambdas(binders, body));
        }
        if !generalized {
            term = indices.iter().cloned().fold(term, Term::app);
        }
        if transport.is_some() || !root {
            term = term.app(column.value.clone());
        }
        for (_, field, _) in lifted {
            term = term.app(field.value.clone());
        }
        if let Some(step) = transport {
            term = step.apply(term);
            if root {
                term = lambdas([column.value.clone()].into_iter(), term);
            }
        }
        Some(term)
    }
}

impl Checker {
    fn var(&self) -> Term {
        Local(self.id(), String::new())
    }

    // Follow trailing binders, then look for typed callbacks even under
    // lets, records, and applications with an arbitrary head.
    fn lower_inner(&self, value: Term, ty: &Term, kind: Elimination, plan: &mut Plan) -> Term {
        if !value.any(&|t| matches!(t, Case(_))) {
            return value;
        }
        match (value, ty) {
            (Lam(i, n, body), Pi(_, j, _, _, range)) => {
                let range = self.subst(range, *j, &Local(i, n.clone()));
                Lam(i, n, Box::new(self.lower_inner(*body, &range, kind, plan)))
            }
            (value @ Case(_), _) => self
                .compile_match(&value, ty, kind, &Recursion::default(), plan)
                .unwrap_or(value),
            (App(f, xs), _) if matches!(&*f, Lam(..)) && xs.len() == 1 => {
                // A block returns its final expression, not a function
                // from the let-bound value. Keep the sharing boundary.
                let Lam(i, n, body) = *f else { unreachable!() };
                plan.probe = true;
                let body = self.lower_inner(*body, ty, kind, plan);
                Lam(i, n, Box::new(body)).app(self.lower_embedded(&xs[0], plan))
            }
            (value, _) => self.lower_embedded(&value, plan),
        }
    }

    fn lower_embedded(&self, value: &Term, plan: &mut Plan) -> Term {
        if let Ann(fun, sig) = value
            && fun.any(&|t| matches!(t, Case(_)))
        {
            plan.probe = true;
            // The callback's result sort is independent of the enclosing
            // definition. This is only a hint; replay checks the motive.
            let (_, result) = inductive::peel(*sig.clone());
            let head = result.named().0;
            let proof = head == "="
                || self
                    .globals
                    .get(head)
                    .is_some_and(|b| inductive::peel(b.ty.clone()).1 == c("Prop"));
            let kind = if proof {
                Elimination::Induct
            } else {
                Elimination::Rec
            };
            let fun = self.lower_inner(*fun.clone(), sig, kind, plan);
            return fun.annotated(self.lower_embedded(sig, plan));
        }
        value.map_children(|t| self.lower_embedded(t, plan))
    }

    // Types can contain ordinary calls with matching arguments too.
    pub(super) fn lower_type(&self, ty: Term) -> Term {
        if self.expand_evidence && ty.any(&|t| matches!(t, Case(_))) {
            self.lower_embedded(&ty, &mut Plan::new())
        } else {
            ty
        }
    }

    pub(super) fn lower_match(
        &self,
        name: &str,
        value: &Term,
        ty: &Term,
        calls: Option<&Recursion>,
    ) -> Option<Term> {
        #[cfg(test)]
        if self.keep_matches {
            return None;
        }
        if !value.any(&|t| matches!(t, Case(_))) {
            return None;
        }
        let expanded = self.expanded_proofs(value, self.proof_signatures.contains(name));
        let value = expanded.as_ref().unwrap_or(value);
        // Proof slots count local binders. Never reinterpret a certificate
        // under inserted hypotheses or in a reordered telescope.
        if value.any(&|x| match x {
            Certificate(i) => !matches!(self.certificates.get(i), Some(proof::Proof::Refl)),
            _ => false,
        }) {
            return None;
        }
        let kind = if self.proof_signatures.contains(name) {
            Elimination::Induct
        } else {
            Elimination::Rec
        };
        let mut plan = Plan::new();
        plan.probe = expanded.is_some();
        let term = self
            .compile_match(
                value,
                ty,
                kind,
                calls.unwrap_or(&Recursion::default()),
                &mut plan,
            )
            .or_else(|| {
                calls
                    .is_none()
                    .then(|| self.lower_inner(value.clone(), ty, kind, &mut plan))
            })?;
        if term == *value || term.references_global(name) || !term.closed() {
            return None;
        }
        if plan.probe && !kernel::Kernel::candidate(self, &term, ty) {
            return None;
        }
        Some(term)
    }

    fn compile_match(
        &self,
        value: &Term,
        ty: &Term,
        kind: Elimination,
        calls: &Recursion,
        plan: &mut Plan,
    ) -> Option<Term> {
        let mut prefix = vec![];
        let mut domains = vec![];
        let mut body = value;
        let mut ty = ty.clone();
        while let Lam(i, n, next) = body {
            let Pi(m, j, _, a, range) = ty else {
                return None;
            };
            let x = Local(*i, n.clone());
            ty = self.subst(&range, j, &x);
            domains.push((m, *i, n.clone(), a));
            prefix.push(x);
            body = next;
        }
        let Case(arms) = body else { return None };
        if !matches!(ty, Pi(..)) {
            plan.probe = true;
            ty = self.nf(&ty);
        }
        let Pi(Mode::Explicit, id, _, domain, mut range) = ty else {
            return None;
        };
        let domain = if self.recursors.contains_key(&kind.name(domain.named().0)) {
            *domain
        } else {
            plan.probe = true;
            self.nf(&domain)
        };
        let (family, args) = domain.named();
        let layout = self.recursors.get(&kind.name(family))?;
        let (params, actual) = args.split_at_checked(layout.implicit - 1)?;
        // Indices may occur anywhere in the prefix, in a different order
        // from the family telescope. The caller keeps the original order.
        let independent = actual
            .iter()
            .enumerate()
            .all(|(j, x)| prefix.contains(x) && !actual[..j].contains(x));
        let indices = if independent {
            actual
        } else if calls.paths_empty() {
            &[]
        } else {
            return None;
        };
        let mut lifted = BTreeSet::new();
        let mut changing = vec![];
        let mut outer = prefix.clone();
        for (j, (_, i, _, a)) in domains.iter().enumerate() {
            // An argument depending on an abstracted index must also move
            // through the motive, even if self calls pass it unchanged.
            if indices.contains(&prefix[j])
                || calls.moving.contains(&j)
                || lifted.iter().any(|i| a.free(*i))
            {
                if params.iter().any(|p| p.free(*i)) {
                    return None;
                }
                lifted.insert(*i);
                outer[j] = self.var();
                if !indices.contains(&prefix[j]) {
                    changing.push((j, prefix[j].clone()));
                }
            }
        }
        for (j, _) in changing.iter().rev() {
            let (m, i, n, a) = domains[*j].clone();
            if domain.free(i) {
                return None;
            }
            range = Box::new(Pi(m, i, n, a, range));
        }
        // A polymorphic result can be too large for recD. For a uniform
        // trailing binder, return a lambda and eliminate at its small
        // codomain instead. For Type itself the private eliminator fixes
        // that result directly: no application of a small motive to Type.
        let mut kind = kind;
        let mut trailing = vec![];
        while kind == Elimination::Rec && self.large(&range) {
            if *range == c("Type") {
                kind = Elimination::Family;
                break;
            }
            let Pi(_, i, _, a, b) = *range else {
                return None;
            };
            if !calls.paths_empty() || !indices.is_empty() || !changing.is_empty() || a.free(id) {
                return None;
            }
            plan.probe = true;
            let arg = self.var();
            range = Box::new(self.subst(&b, i, &arg));
            trailing.push(arg);
        }
        let x = self.var();
        let goal = self.subst(&range, id, &x);
        let column = Column {
            value: x,
            ty: domain.clone(),
        };
        let rows: Vec<_> = arms
            .iter()
            .map(|(p, branch)| Arm {
                slots: vec![(p, column.clone())],
                branch,
            })
            .collect();
        let mut matrix = Matrix {
            env: self,
            kind,
            calls,
            changing: &changing,
            trailing: &trailing,
            indices,
            plan,
        };
        let mut term = matrix.split(&rows, &column, &goal, None, &Facts::new())?;
        if !trailing.is_empty() {
            let value = self.var();
            term = term.app(value.clone());
            outer.push(value);
            outer.extend(trailing);
        } else if !changing.is_empty() || !indices.is_empty() || !calls.history.is_empty() {
            let value = self.var();
            let mut target = calls
                .history
                .erased(kind)
                .then(|| self.subst(&range, id, &value));
            for index in indices {
                let pos = prefix.iter().position(|x| x == index)?;
                term = term.app(outer[pos].clone());
                if let Local(i, _) = index {
                    target = target.map(|ty| self.subst(&ty, *i, &outer[pos]));
                }
            }
            term = term.app(value.clone());
            term = if let Some(target) = target {
                let table = self.var();
                let read = calls.history.read(&table, &[]);
                term.app(target).app(lambdas([table].into_iter(), read))
            } else {
                calls.history.read(&term, &[])
            };
            for (j, _) in &changing {
                term = term.app(outer[*j].clone());
            }
            outer.push(value);
        }
        Some(lambdas(outer.into_iter(), term))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixed_and_changing_arguments_become_ordinary_handlers() {
        let src = r"Tree a ::= Leaf a | Branch (Tree a) (Tree a)
sum : Tree Nat -> Nat
sum = \{ Branch a b => sum a + sum b; Leaf n => n; }
acc : Nat -> Nat -> Nat
acc = n => \{ NatZero => n; NatSucc k => acc (NatSucc n) k; }
repeat : {p : Prop} -> p -> Nat -> p
repeat = h => \{ NatZero => h; NatSucc n => repeat h n; }
a : sum (Branch (Leaf 3) (Leaf 4)) === 7
a = Refl
b : acc 4 3 === 7
b = Refl";
        let mut base = Checker::default();
        base.prelude();
        let env = base.checked_library(&bundled(src).unwrap()).unwrap();
        for (name, rec) in [
            ("sum", "recTree"),
            ("acc", "recNat"),
            ("repeat", "inductNat"),
            (naktam_core::compact::LIST_COMPARE, "recList"),
        ] {
            assert!(!env.recursive.contains_key(name), "{name}");
            let body = &env.defs[name];
            assert!(!body.references_global(name));
            assert!(body.references_global(rec));
        }
    }
    #[test]
    fn lowering_matches_legacy_replay_on_constructor_inputs() {
        let p = bundled(
            r"choose : Option Nat -> Nat
choose = \{ Some n => n; None => 9; }
count : Nat -> Nat -> Nat
count = n => \{ NatSucc k => count (NatSucc n) k; NatZero => n; }",
        )
        .unwrap();
        let mut base = Checker::default();
        base.prelude();
        let replay = |keep_matches| {
            let mut env = base.prelude_context();
            env.keep_matches = keep_matches;
            env.elaborate(&p);
            assert!(env.report.errors.is_empty());
            kernel::Kernel::compat(&base)
                .recheck_library(&p, &env)
                .unwrap()
        };
        let old = replay(true);
        let new = replay(false);
        assert!(matches!(old.defs["choose"], Case(_)));
        assert!(old.recursive.contains_key("count"));
        assert!(new.defs["choose"].references_global("recOption"));
        assert!(!new.recursive.contains_key("count"));
        for i in 0..15u8 {
            let n = Nat(i.into());
            for term in [
                c("choose").app(c("None").app(c("Nat"))),
                c("choose").app(call("Some", [c("Nat"), n.clone()])),
                call("count", [n.clone(), n]),
            ] {
                assert_eq!(old.nf(&term), new.nf(&term), "{term}");
            }
        }
    }

    #[test]
    fn independent_indices_are_consumed_by_the_motive() {
        let src = r"D : Nat -> Type
D ::= { Z : D 0; S : {n : Nat} -> D n -> D (n + 1); }
count : {n : Nat} -> D n -> Nat
count = \{ Z => 0; S x => NatSucc (count x); }
countIsIndex : {n : Nat} -> (d : D n) -> count d === n
countIsIndex = \{ Z => Refl; S x => rewrite (k => NatSucc (count x) === NatSucc k) (countIsIndex x) Refl; }
main = count (S (S Z))";
        let mut base = Checker::default();
        base.prelude();
        let env = base.checked_library(&bundled(src).unwrap()).unwrap();
        assert!(env.defs["count"].references_global("recD"));
        assert!(env.defs["countIsIndex"].references_global("inductD"));
        assert!(!env.recursive.contains_key("count"));
        assert!(!env.recursive.contains_key("countIsIndex"));
        assert_eq!(env.nf(&c("main")), Nat(2u8.into()));
    }

    #[test]
    fn ordered_nested_tests_preserve_bindings_and_block_on_neutrals() {
        let src = r"Flags ::= FlagsOf (Option Bool) Bool
pick : Flags -> Nat
pick = \{ FlagsOf _ True => 1; FlagsOf (Some True) _ => 2; _ => 3; }
keep : Flags -> Option Bool
keep = \{ FlagsOf (Some False) _ => None; FlagsOf x _ => x; }
identity : (x : Option Bool) -> x === x
identity = \{ Some True => Refl; Some False => Refl; None => Refl; }";
        let mut base = Checker::default();
        base.prelude();
        let env = base.checked_library(&bundled(src).unwrap()).unwrap();
        for n in ["pick", "keep", "identity"] {
            assert!(!env.defs[n].any(&|t| matches!(t, Case(_))), "{n}");
        }
        assert!(env.defs["identity"].references_global("inductBool"));
        let n = |x: u8| Nat(x.into());
        let some = |v| call("Some", [c("Bool"), v]);
        let pick = |x, y| env.nf(&c("pick").app(call("FlagsOf", [some(x), y])));
        let neutral = env.var();
        assert_eq!(pick(neutral.clone(), c("True")), n(1));
        assert_eq!(pick(c("True"), c("False")), n(2));
        assert_eq!(pick(c("False"), c("False")), n(3));
        // Splitting on the first column before the second would incorrectly
        // get stuck above; skipping the neutral second column would give 3.
        assert!(!matches!(pick(c("False"), neutral), Nat(_)));
        assert_eq!(
            env.nf(&c("keep").app(call("FlagsOf", [some(c("True")), c("False")]))),
            some(c("True"))
        );
        assert_eq!(
            env.nf(&c("keep").app(call("FlagsOf", [some(c("False")), c("True")]))),
            c("None").app(c("Bool"))
        );
    }

    #[test]
    fn indexed_handlers_abstract_nontrailing_indices_and_dependent_arguments() {
        let src = r"D : Nat -> Type
D ::= { Z : D 0; S : {n : Nat} -> D n -> D (n + 1); }
count : {n : Nat} -> Nat -> D n -> Nat
count = acc => \{ Z => acc; S x => count (NatSucc acc) x; }
read : {n : Nat} -> Nat -> D n -> Nat
read = k => \{ Z => k; S x => k + n; }
proof : {n : Nat} -> (k : Nat) -> (d : D n) -> read k d === k + n
proof = k => \{ Z => Refl; S x => Refl; }
unwrap : {n : Nat} -> D n -> D n -> Nat
unwrap = x => \{ Z => 0; S y => read 0 x; }
jump : {n : Nat} -> D n -> Nat
jump = \{ Z => 0; S Z => 1; S (S x) => 2 + jump x; }
main = [count 10 (S (S Z)), read 4 (S (S Z)), unwrap (S Z) (S Z), jump (S (S (S Z)))]";
        let mut base = Checker::default();
        base.prelude();
        let env = base.checked_library(&bundled(src).unwrap()).unwrap();
        for name in ["count", "read", "proof", "unwrap", "jump"] {
            let rec = if name == "proof" { "inductD" } else { "recD" };
            assert!(env.defs[name].references_global(rec), "{name}");
            assert!(!env.recursive.contains_key(name));
        }
        assert_eq!(
            env.nf(&c("main")),
            List([12u8, 6, 1, 3].map(|n| Nat(n.into())).to_vec())
        );
    }

    #[test]
    fn computed_index_requires_checked_transport() {
        let src = r"Tag : Nat -> Type
Tag ::= { Mk : {n : Nat} -> (x : Nat) -> (x === n) -> Tag (n + 1); }
read : (k : Nat) -> Tag (k + 1) -> Nat
read = k => \{ Mk x p => x; }
get : (k : Nat) -> Tag (k + 1) -> Sigma Nat (x => x === k)
get = k => \{ Mk x p => Pair x p; }
Field : Nat -> Type
Field ::= { EmptyField : Field 0; Mark : {n : Nat} -> (n === 0) -> Field (n + 1); }
unmark : (k : Nat) -> Field (k + 1) -> k === 0
unmark = k => \{ Mark p => p; }";
        let mut base = Checker::default();
        base.prelude();
        let env = base.checked_library(&bundled(src).unwrap()).unwrap();
        assert!(env.defs["read"].references_global("recTag"));
        assert!(env.defs["get"].references_global("transport"));
        assert!(!env.defs["get"].any(&|x| matches!(x, Case(_))));
        assert!(env.defs["unmark"].references_global("inductField"));
        assert!(env.defs["unmark"].references_global("rewrite"));
        assert!(env.defs["unmark"].references_global("#index.clash"));
    }

    #[test]
    fn nested_tests_generalize_later_dependent_fields() {
        let src = r"T : Bool -> Type
T = \{ True => Nat; False => Bool; }
D ::= { Mk : (b : Bool) -> (x : T b) -> (x === x) -> D; }
f : D -> Nat
f = \{ Mk True n _ => n; Mk False _ _ => 0; }
main = [f (Mk True 4 Refl), f (Mk False True Refl)]";
        let mut base = Checker::default();
        base.prelude();
        let env = base.checked_library(&bundled(src).unwrap()).unwrap();
        assert!(env.defs["f"].references_global("recBool"));
        assert!(!env.defs["f"].any(&|t| matches!(t, Case(_))));
        assert_eq!(
            env.nf(&c("main")),
            List(vec![Nat(4u8.into()), Nat(0u8.into())])
        );
    }
    #[test]
    fn moved_proofs_use_binders_and_checked_theorems_not_certificate_slots() {
        let p = bundled(include_str!("../../../tests/branch-proofs.nk")).unwrap();
        let mut base = Checker::default();
        base.prelude();
        let mut core = base.prelude_context();
        core.elaborate(&p);
        assert!(core.report.errors.is_empty(), "{:?}", core.report.errors);
        for name in ["flip", "positive", "memberProof", "allProof", "project"] {
            let body = &core.defs[name];
            assert!(!body.references_global(name));
            assert!(
                !body.any(&|x| matches!(x, Case(_) | Certificate(_))),
                "{name}: {body}"
            );
        }
        for theorem in ["inductNat", "#subst"] {
            assert!(core.defs["flip"].references_global(theorem));
        }
        core.certificates.clear();
        kernel::Kernel::new(&base)
            .recheck_library(&p, &core)
            .unwrap();
    }
    #[test]
    fn literal_offset_clashes_do_not_expand_a_large_natural() {
        let src = r"D : Nat -> Type
D ::= { Z : D 0; S : {n : Nat} -> D n -> D (n + 1000000000000000000000); }
shrink : {n : Nat} -> D (n + 1000000000000000000000) -> D n
shrink = \{ S x => x; }
isZero : D 0 -> Bool
isZero = \{ Z => True; }
main = isZero (shrink (S Z))";
        let p = bundled(src).unwrap();
        let mut base = Checker::default();
        base.prelude();
        let mut core = base.prelude_context();
        core.elaborate(&p);
        assert!(core.report.errors.is_empty(), "{:?}", core.report.errors);
        let env = kernel::Kernel::new(&base)
            .recheck_library(&p, &core)
            .unwrap();
        assert!(env.defs["shrink"].references_global("#index.cancelOffset"));
        assert!(env.defs["isZero"].references_global("#index.step"));
        assert_eq!(env.nf(&c("main")), c("True"));
    }
}
