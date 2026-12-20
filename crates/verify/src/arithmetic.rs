//! Check integer definitions and rewrite laws with the shortcuts disabled.
use super::*;
use anyhow::{Result as Checked, ensure};
use naktam_core::compact::{QUOTIENT, SUCC, calculate, quotient};
use naktam_elab::resolve::Resolver;
use num_bigint::BigUint;

fn resolve(source: &str) -> Checked<naktam_syntax::File> {
    let mut file = naktam_syntax::parse(source)?;
    let names = [
        ("add", "+"),
        ("subtract", "-"),
        ("multiply", "*"),
        ("quotient", QUOTIENT),
        ("subst", "#subst"),
    ]
    .into_iter()
    .map(|(name, op)| (name.into(), op.into()))
    .collect();
    Resolver::new(0, names, BTreeMap::new()).items(&mut file)?;
    Ok(file)
}

fn program(source: &str) -> Checked<Program> {
    Ok(naktam_elab::elaborate(&resolve(source)?, vec![])?)
}

const OPERATIONS: &str = concat!(
    include_str!("naturals.nk"),
    "\n",
    include_str!("arithmetic.nk")
);
pub(super) static NATURALS: LazyLock<Program> =
    LazyLock::new(|| program(OPERATIONS).expect("natural operations"));

// Only contract a binary operation to zero or a matched operand. This
// fragment needs neither recursive rewriting nor substitution under binders.
#[derive(Clone)]
enum Pattern {
    ZeroLeft,
    ZeroRight,
    Same,
}

impl Pattern {
    // Use the same matcher on the proof statement and at the use site.
    fn bind<'a>(&self, x: &'a Term, y: &'a Term) -> Option<&'a Term> {
        let zero = BigUint::default();
        match self {
            Self::ZeroLeft if matches!(x, Nat(n) if n == &zero) => Some(y),
            Self::ZeroRight if matches!(y, Nat(n) if n == &zero) => Some(x),
            Self::Same if x == y => Some(x),
            _ => None,
        }
    }
}

#[derive(Clone)]
pub(super) struct Law {
    theorem: String,
    op: String,
    pattern: Pattern,
    returns_zero: bool,
}

impl Law {
    fn read(name: &str, ty: &Term) -> Option<Self> {
        let Pi(Mode::Explicit, i, _, domain, body) = ty else {
            return None;
        };
        let ("=", [carrier, lhs, rhs]) = body.named() else {
            return None;
        };
        let (op @ ("+" | "-" | "*"), [x, y]) = lhs.named() else {
            return None;
        };
        if **domain != c("Nat") || carrier != domain.as_ref() {
            return None;
        }
        let pattern = [Pattern::ZeroLeft, Pattern::ZeroRight, Pattern::Same]
            .into_iter()
            .find(|p| matches!(p.bind(x, y), Some(Local(j, _)) if i == j))?;
        let zero = Nat(BigUint::default());
        if !matches!(rhs, Local(j, _) if i == j) && rhs != &zero {
            return None;
        }
        Some(Self {
            theorem: format!("#law.{name}"),
            op: op.into(),
            pattern,
            returns_zero: rhs == &zero,
        })
    }

    fn reduce(&self, op: &str, x: &Term, y: &Term) -> Option<Term> {
        if self.op != op {
            return None;
        }
        let value = self.pattern.bind(x, y)?;
        Some(if self.returns_zero {
            Nat(BigUint::default())
        } else {
            value.clone()
        })
    }
}

impl Checker {
    pub(super) fn arithmetic(&mut self) -> Checked<()> {
        *self = self.checked_library(&NATURALS)?;
        self.enable_arithmetic(&program(include_str!("natural-laws.nk"))?)
    }

    // The constructor equations are definitional. Check them on rigid
    // variables, not a sample of machine integers. The other rewrites need
    // induction. Compile only their rechecked statements, never user equations.
    fn enable_arithmetic(&mut self, laws: &Program) -> Checked<()> {
        ensure!(self.arithmetic_laws.is_none(), "arithmetic already enabled");
        let binary = arrow(c("Nat"), arrow(c("Nat"), c("Nat")));
        for op in ["+", "-", "*"] {
            ensure!(
                self.globals
                    .get(op)
                    .is_some_and(|b| self.defeq(&b.ty, &binary)),
                "invalid `{op}` signature"
            );
        }
        // The worker has three natural inputs and a fixed argument that may
        // depend on the divisor, but not the shrinking dividend. The checked
        // divide application, not this shortcut, checks the actual proof type.
        let worker = self
            .globals
            .get(QUOTIENT)
            .ok_or_else(|| anyhow::anyhow!("missing quotient"))?;
        let (inputs, result) = inductive::peel(worker.ty.clone());
        ensure!(
            inputs.len() == 4
                && result == c("Nat")
                && [0, 1, 3].into_iter().all(|i| inputs[i].3 == c("Nat"))
                && !inputs[2].3.free(inputs[0].1),
            "invalid quotient signature"
        );
        let x = Local(self.id(), "x".into());
        let y = Local(self.id(), "y".into());
        let h = Local(self.id(), "nz".into());
        let left = Local(self.id(), "left".into());
        let z = Nat(0u8.into());
        let succ = |n: &Term| c(SUCC).app(n.clone());
        let bin = |op, x: &Term, y: &Term| call(op, [x.clone(), y.clone()]);
        let count =
            |x: &Term, k: &Term| call(QUOTIENT, [x.clone(), y.clone(), h.clone(), k.clone()]);
        for (lhs, rhs) in [
            (bin("+", &x, &z), x.clone()),
            (bin("+", &x, &succ(&y)), succ(&bin("+", &x, &y))),
            (bin("*", &x, &z), z.clone()),
            (bin("*", &x, &succ(&y)), bin("+", &bin("*", &x, &y), &x)),
            (bin("-", &z, &y), z.clone()),
            (bin("-", &succ(&x), &z), succ(&x)),
            (bin("-", &succ(&x), &succ(&y)), bin("-", &x, &y)),
            (count(&z, &left), z.clone()),
            (
                count(&succ(&x), &z),
                succ(&count(&x, &bin("-", &y, &Nat(1u8.into())))),
            ),
            (count(&succ(&x), &succ(&left)), count(&x, &left)),
        ] {
            if let (op, [a, b]) = lhs.named() {
                ensure!(
                    self.constructor_step(op, a, b).as_ref() == Some(&rhs),
                    "wrong symbolic step for {lhs}"
                );
            }
            ensure!(self.defeq(&lhs, &rhs), "invalid equation: {lhs} = {rhs}");
        }
        let checked = self.checked_library(laws)?;
        // Validate every alias before modifying the environment. Only
        // the signatures of checked proofs, never their bodies, escape.
        let mut interface = kernel::Kernel::new(self);
        let mut rules = vec![];
        let mut aliases = vec![];
        for item in &laws.items {
            if let ItemKind::Def(name, _) = &item.kind {
                let ty = &checked.globals[name].ty;
                let rule = Law::read(name, ty)
                    .ok_or_else(|| anyhow::anyhow!("invalid law `{name}`: {ty}"))?;
                ensure!(
                    interface.opaque(&rule.theorem, ty)? == c("Prop"),
                    "not a theorem"
                );
                aliases.push((rule.theorem.clone(), ty.clone()));
                rules.push(rule);
            }
        }
        self.fresh.set(checked.fresh.get());
        for (name, ty) in aliases {
            self.install(&name, ty, None, Role::Theorem);
        }
        self.arithmetic_laws = Some(rules);
        Ok(())
    }

    // Reify direct symbolic equalities as checked applications. A local
    // operand can be synthesized again without unfolding a stuck family.
    pub(super) fn law_witness(&self, goal: &Term) -> Option<Term> {
        let ("=", [a, left, right]) = goal.named() else {
            return None;
        };
        if left == right || !matches!(a.named(), ("Nat" | "Bool", [])) {
            return None;
        }
        let laws = self.arithmetic_laws.as_ref()?;
        let direct = |lhs: &Term, rhs: &Term| {
            let (op, [x, y]) = lhs.named() else {
                return None;
            };
            let law = laws
                .iter()
                .find(|l| l.reduce(op, x, y).as_ref() == Some(rhs))?;
            let arg @ Local(..) = law.pattern.bind(x, y)? else {
                return None;
            };
            Some(c(&law.theorem).app(arg.clone()))
        };
        direct(left, right)
            .or_else(|| {
                let proof = direct(right, left)?;
                self.globals.get("sym")?;
                Some(call("sym", [a.clone(), right.clone(), left.clone(), proof]))
            })
            .or_else(|| {
                if !self.expand_evidence || goal.metas() {
                    return None;
                }
                self.rewrite_goal(goal, 16)
            })
    }

    // Find one theorem application under an application spine, never
    // across a binder. The surrounding type becomes the motive
    // of ordinary equality elimination; the kernel checks that it really
    // is a family, including any dependent arguments in the spine.
    fn law_context(&self, t: &Term, hole: Id) -> Option<(Term, Term, Term, Term)> {
        let App(head, args) = t else { return None };
        if let (op, [x, y]) = t.named() {
            for law in self.arithmetic_laws.as_ref()? {
                if let Some(rhs) = law.reduce(op, x, y) {
                    let arg = law.pattern.bind(x, y)?;
                    let proof = c(&law.theorem).app(arg.clone());
                    return Some((Local(hole, String::new()), t.clone(), rhs, proof));
                }
            }
        }
        for (i, arg) in args.iter().enumerate() {
            if let Some((ctx, from, to, proof)) = self.law_context(arg, hole) {
                let mut args = args.clone();
                args[i] = ctx;
                return Some((App(head.clone(), args), from, to, proof));
            }
        }
        None
    }

    fn rewrite_goal(&self, goal: &Term, budget: usize) -> Option<Term> {
        let budget = budget.checked_sub(1)?;
        let id = self.id();
        let (ctx, from, to, proof) = self.law_context(goal, id)?;
        let next = self.nf(&self.subst(&ctx, id, &to));
        let ("=", [_, x, y]) = next.named() else {
            return None;
        };
        let rest = if self.defeq(x, y) {
            c("#proof")
        } else {
            self.rewrite_goal(&next, budget)?
        };
        let reverse = call("sym", [c("Nat"), from.clone(), to.clone(), proof]);
        let family = Lam(id, String::new(), Box::new(ctx));
        Some(call("rewrite", [c("Nat"), to, from, family, reverse, rest]))
    }

    // Join the synthesized and expected indices by explicit substitutions.
    // Keep named families in the motives, even when their applications
    // simplify to a product. Replay must type-check each intermediate step.
    pub(super) fn transport_laws(&self, value: &Term, got: &Term, want: &Term) -> Option<Term> {
        if !self.expand_evidence
            || got == want
            || got.metas()
            || want.metas()
            || !self.globals.contains_key("sym")
            || self.defeq(got, want)
        {
            return None;
        }
        let op = if self.predicate(got) || self.predicate(want) {
            "rewrite"
        } else {
            "transport"
        };
        let mut left = got.clone();
        let mut right = want.clone();
        let mut result = value.clone();
        let mut back = vec![];
        for _ in 0..16 {
            let id = self.id();
            let family = |ctx| Lam(id, String::new(), Box::new(ctx));
            if let Some((ctx, from, to, proof)) = self.law_context(&left, id) {
                left = self.subst(&ctx, id, &to);
                result = call(op, [c("Nat"), from, to, family(ctx), proof, result]);
            } else {
                let (ctx, from, to, proof) = self.law_context(&right, id)?;
                right = self.subst(&ctx, id, &to);
                let reverse = call("sym", [c("Nat"), from.clone(), to.clone(), proof]);
                back.push(call(op, [c("Nat"), to, from, family(ctx), reverse]));
            }
            if self.defeq(&left, &right) {
                return Some(back.into_iter().rev().fold(result, |x, f| f.app(x)));
            }
        }
        None
    }

    // The same constructor equations checked above, keeping the recursive
    // result named rather than exposing the entire recursor in an open index.
    pub(super) fn constructor_step(&self, op: &str, x: &Term, y: &Term) -> Option<Term> {
        let zero = |n: &Term| matches!(n, Nat(k) if *k == BigUint::default());
        let pred = |n: &Term| match n {
            Nat(k) if !zero(n) => Some(Nat(k - 1u8)),
            _ if let (SUCC, [v]) = n.named() => Some(v.clone()),
            _ => self.successor(n).cloned(),
        };
        Some(match op {
            "+" if zero(y) => x.clone(),
            "+" => c(SUCC).app(call("+", [x.clone(), pred(y)?])),
            "*" if zero(y) => y.clone(),
            "*" => call("+", [call("*", [x.clone(), pred(y)?]), x.clone()]),
            "-" if zero(x) => x.clone(),
            "-" if zero(y) && pred(x).is_some() => x.clone(),
            "-" => call("-", [pred(x)?, pred(y)?]),
            _ => return None,
        })
    }

    // Keep a neutral application compact when unfolding would expand a
    // literal offset, factor or dividend.
    pub(super) fn integer(&self, op: &str, args: &[Term]) -> Option<Term> {
        self.arithmetic_laws.as_ref()?;
        if op == QUOTIENT {
            if let [Nat(x), Nat(n), _, Nat(left)] = args
                && let Some(result) = quotient(x, n, left)
            {
                return Some(Nat(result));
            }
            return Some(call(op, args.iter().cloned()));
        }
        let [x, y] = args else { return None };
        if !matches!(op, "+" | "-" | "*") {
            return None;
        }
        if let (Nat(a), Nat(b)) = (x, y) {
            return Some(Nat(calculate(op, a, b)?));
        }
        let zero = BigUint::default();
        let neutral = || call(op, [x.clone(), y.clone()]);
        Some(match (op, x, y) {
            ("+", _, Nat(b)) if b != &zero => neutral(),
            ("*", _, Nat(b)) if b > &1u8.into() => neutral(),
            ("-", Nat(a), _) if a == &zero => return None,
            ("-", _, _) if !self.is_constructor(y) => neutral(),
            _ => return None,
        })
    }

    pub(super) fn rewrite(&self, op: &str, args: &[Term]) -> Option<Term> {
        let [x, y] = args else {
            return None;
        };
        self.arithmetic_laws
            .as_ref()?
            .iter()
            .find_map(|law| law.reduce(op, x, y))
    }

    // Inversion, coverage and constructor views must not assume anything
    // about addition while the definitions and proofs are being checked.
    pub(super) fn offset<'a>(&self, t: &'a Term) -> Option<(&'a Term, &'a BigUint)> {
        match t.named() {
            ("+", [x, Nat(k)]) if self.arithmetic_laws.is_some() => Some((x, k)),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const LAWS: &str = include_str!("natural-laws.nk");

    fn arithmetic(source: &str) -> Checker {
        let mut base = Checker::default();
        base.global("Type", c("#Kind"), None);
        base.global("Prop", c("Type"), None);
        let data = base
            .checked_library(&bundled(include_str!("data.nk")).unwrap())
            .unwrap();
        data.checked_library(&program(source).unwrap()).unwrap()
    }

    #[test]
    fn well_typed_changes_to_the_recursions_do_not_inherit_integer_shortcuts() {
        for (from, to) in [
            ("NatSucc (add x n)", "add x n"),
            ("add (multiply x n) x", "add (multiply x n) n"),
            ("subtract x y", "subtract x 0"),
            ("n => nz => left => 0", "n => nz => left => 1"),
            ("nz (n - 1)", "nz n"),
            ("quotient x n nz left", "quotient x n nz 0"),
        ] {
            let mut env = arithmetic(&OPERATIONS.replace(from, to));
            let err = env.enable_arithmetic(&program(LAWS).unwrap()).unwrap_err();
            assert!(err.to_string().contains("invalid equation"), "{err:#}");
            assert!(env.arithmetic_laws.is_none());
        }
    }

    #[test]
    fn literal_subtraction_does_not_rely_on_a_symbolic_rewrite_being_installed() {
        // The proof of x - 0 would also catch this change, but the choice
        // of symbolic laws must not determine whether literals are safe.
        let mut env = arithmetic(&OPERATIONS.replace("NatZero => NatSucc x;", "NatZero => x;"));
        let laws = program("").unwrap();
        let err = env.enable_arithmetic(&laws).unwrap_err();
        assert!(err.to_string().contains("invalid equation"), "{err:#}");
        assert!(env.arithmetic_laws.is_none());
    }

    #[test]
    fn countdown_shortcut_agrees_with_recursion_even_between_resets() {
        let reference = arithmetic(OPERATIONS);
        let mut fast = arithmetic(OPERATIONS);
        fast.enable_arithmetic(&program(LAWS).unwrap()).unwrap();
        let nz = Local(reference.id(), "nz".into());
        let count = |x: u8, n: u8, left: u8| {
            call(
                QUOTIENT,
                [Nat(x.into()), Nat(n.into()), nz.clone(), Nat(left.into())],
            )
        };
        for x in 0..=12 {
            for n in 1..=5 {
                for left in 0..=6 {
                    let t = count(x, n, left);
                    assert_eq!(fast.nf(&t), reference.nf(&t), "x={x}, n={n}, left={left}");
                }
                assert_eq!(fast.nf(&count(x, n, n - 1)), Nat((x / n).into()));
            }
        }
        // Invalid calls cannot compute just because a proof slot was filled.
        let zero = count(12, 0, 0);
        assert_eq!(fast.nf(&zero), zero);
    }

    #[test]
    fn rewrite_laws_cannot_assume_themselves_or_expand_terms() {
        let mut env = arithmetic(OPERATIONS);
        let x = Local(env.id(), "x".into());
        let plus_one = call("+", [x.clone(), Nat(1u8.into())]);
        assert!(env.offset(&plus_one).is_none());
        let sub = call("-", [x.clone(), x]);
        assert_ne!(env.nf(&sub), Nat(0u8.into()));
        let circular = LAWS.replace("NatSucc n => subtractSelf n", "NatSucc n => Refl");
        let err = env
            .enable_arithmetic(&program(&circular).unwrap())
            .unwrap_err();
        assert!(
            err.to_string().contains("cannot establish evidence"),
            "{err:#}"
        );
        for statement in [
            "x === x + 0",
            "x + 0 === x + 0",
            "x === x",
            "(x + 0) + 0 === x",
        ] {
            let other = format!("{LAWS}\nextra : (x : Nat) -> {statement}\nextra = x => Refl");
            let err = env
                .enable_arithmetic(&program(&other).unwrap())
                .unwrap_err();
            assert!(err.to_string().contains("invalid law `extra`"), "{err:#}");
        }
        assert!(env.arithmetic_laws.is_none());
        env.enable_arithmetic(&program(LAWS).unwrap()).unwrap();
        assert!(env.offset(&plus_one).is_some());
        assert_eq!(env.nf(&sub), sub);
        assert_eq!(env.simplify(&sub), Nat(0u8.into()));
    }

    #[test]
    fn conversion_distinguishes_computation_from_compatibility() {
        let mut env = arithmetic(OPERATIONS);
        env.enable_arithmetic(&program(LAWS).unwrap()).unwrap();
        let x = Local(env.id(), "x".into());
        let z = Nat(0u8.into());
        assert!(env.defeq(&call("+", [x.clone(), z.clone()]), &x));
        for (op, a, b, rhs) in [
            ("+", &z, &x, &x),
            ("*", &z, &x, &z),
            ("-", &x, &z, &x),
            ("-", &x, &x, &z),
        ] {
            let lhs = call(op, [a.clone(), b.clone()]);
            assert!(!env.defeq(&lhs, rhs), "{lhs}");
            assert!(env.compatible(&lhs, rhs), "{lhs}");
        }
        // Force comparison to open the lambda bodies under a rigid local.
        let lam = |b| Lam(1, "n".into(), Box::new(b));
        let n = Local(1, "n".into());
        let a = lam(call("+", [z, n.clone()]));
        let b = lam(n);
        assert!(env.compatible(&a, &b));
        assert!(!env.defeq(&a, &b));
    }

    #[test]
    fn rewrites_follow_the_checked_statements_not_the_names() {
        let mut env = arithmetic(OPERATIONS);
        let x = Local(env.id(), "x".into());
        let sub = call("-", [x.clone(), x.clone()]);
        let alternate = LAWS
            .replace("x - x === 0", "0 - x === 0")
            .replace("zeroAdd", "plusLeft");
        env.enable_arithmetic(&program(&alternate).unwrap())
            .unwrap();
        assert_eq!(env.nf(&sub), sub);
        assert_eq!(env.simplify(&call("+", [Nat(0u8.into()), x.clone()])), x);
    }
}
