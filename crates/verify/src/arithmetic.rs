//! Check integer definitions and rewrite laws with the shortcuts disabled.
use super::*;
use anyhow::{Context, Result as Checked, ensure};
use naktam_core::compact::{Integer, QUOTIENT};
use naktam_elab::resolve::Resolver;
use naktam_kernel::Steps;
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
const STEPS: &str = include_str!("natural-steps.nk");

// A checked law is a flat pattern with one bound natural, possibly
// repeated. None denotes that parameter; Some denotes a fixed literal.
// No expansion or substitution under a binder is possible.
#[derive(Clone)]
pub(super) struct Law {
    theorem: String,
    op: String,
    inputs: [Option<BigUint>; 2],
    output: Option<BigUint>,
}

impl Law {
    fn read(name: &str, ty: &Term) -> Option<Self> {
        let Pi(Mode::Explicit, i, _, domain, body) = ty else {
            return None;
        };
        let ("=", [carrier, lhs, rhs]) = body.named() else {
            return None;
        };
        let (op, [x, y]) = lhs.named() else {
            return None;
        };
        if Integer::named(op)?.arity() != 2 || **domain != c("Nat") || carrier != domain.as_ref() {
            return None;
        }
        let atom = |t: &Term| match t {
            Local(j, _) if i == j => Some(None),
            Nat(k) => Some(Some(k.clone())),
            _ => None,
        };
        let inputs = [atom(x)?, atom(y)?];
        if inputs.iter().all(Option::is_some) {
            return None;
        }
        Some(Self {
            theorem: format!("#law.{name}"),
            op: op.into(),
            inputs,
            output: atom(rhs)?,
        })
    }

    // Return the very argument used to simplify the expression. Witness
    // generation must not reinterpret the statement or guess an operand.
    fn apply<'a>(&self, op: &str, x: &'a Term, y: &'a Term) -> Option<(&'a Term, Term)> {
        if op != self.op {
            return None;
        }
        let mut arg = None;
        for (pattern, value) in self.inputs.iter().zip([x, y]) {
            match pattern {
                Some(k) if !matches!(value, Nat(n) if n == k) => return None,
                Some(_) => (),
                None if arg.is_some_and(|v| v != value) => return None,
                None => arg = Some(value),
            }
        }
        let arg = arg?;
        Some((arg, self.output.clone().map_or_else(|| arg.clone(), Nat)))
    }
}

fn check_steps(env: &Checker, contracts: &Program) -> Checked<Steps> {
    ensure!(!env.compact_enabled(), "arithmetic already enabled");
    env.check_layouts(
        &resolve(include_str!("integer-layouts.nk"))?,
        &Integer::ALL.map(Integer::name),
    )?;
    let verified = env.checked_library(contracts).context("invalid equation")?;
    let mut equations = Vec::new();
    for (name, ty) in &verified.signatures {
        let (params, goal) = inductive::peel(ty.clone());
        let (lhs, rhs) = verified.computation(name, &goal, "Nat")?;
        equations.push((name.clone(), params.len(), lhs.clone(), rhs.clone()));
    }
    Steps::compile(env, equations)
}

impl Checker {
    pub(super) fn arithmetic(&mut self) -> Checked<()> {
        let mut staged = self.checked_library(&NATURALS)?;
        staged.enable_arithmetic(&program(include_str!("natural-laws.nk"))?)?;
        *self = staged;
        Ok(())
    }

    // The constructor equations are definitional. Check them on rigid
    // variables, not a sample of machine integers. The other rewrites need
    // induction. Compile only their rechecked statements, never user equations.
    fn enable_arithmetic(&mut self, laws: &Program) -> Checked<()> {
        let steps = check_steps(self, &program(STEPS)?)?;
        let batch = self.sealed_batch(laws)?;
        // Only a closed Nat equation is eligible for the private alias.
        let mut rules = vec![];
        let mut aliases = vec![];
        for export in batch.exports {
            let (name, ty) = (export.name, export.ty);
            let rule = Law::read(&name, &ty)
                .ok_or_else(|| anyhow::anyhow!("invalid law `{name}`: {ty}"))?;
            ensure!(
                export.theorem && !self.globals.contains_key(&rule.theorem),
                "invalid law alias `{name}`"
            );
            aliases.push((rule.theorem.clone(), ty));
            rules.push(rule);
        }
        self.fresh.set(batch.fresh);
        for (name, ty) in aliases {
            self.install(&name, ty, None, Role::Theorem);
        }
        self.steps = Some(steps.into());
        self.arithmetic_laws = rules;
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
        let laws = &self.arithmetic_laws;
        let direct = |lhs: &Term, rhs: &Term| {
            let (op, [x, y]) = lhs.named() else {
                return None;
            };
            laws.iter().find_map(|law| {
                let (arg @ Local(..), result) = law.apply(op, x, y)? else {
                    return None;
                };
                (result == *rhs).then(|| c(&law.theorem).app(arg.clone()))
            })
        };
        direct(left, right)
            .or_else(|| {
                let proof = direct(right, left)?;
                self.globals.get("sym")?;
                Some(call("sym", [a.clone(), right.clone(), left.clone(), proof]))
            })
            .or_else(|| {
                if goal.metas() {
                    return None;
                }
                let simple = self.simplify(goal);
                let ("=", [_, x, y]) = simple.named() else {
                    return None;
                };
                if !self.defeq(x, y) {
                    return None;
                }
                self.transport_laws(&c("#proof"), &simple, goal)
            })
    }

    // Find one theorem application under an application spine, never
    // across a binder. The surrounding type becomes the motive
    // of ordinary equality elimination; the kernel checks that it really
    // is a family, including any dependent arguments in the spine.
    fn law_context(&self, t: &Term, hole: Id) -> Option<(Term, Term, Term, Term)> {
        let App(head, args) = t else { return None };
        if let (op, [x, y]) = t.named() {
            for law in &self.arithmetic_laws {
                if let Some((arg, rhs)) = law.apply(op, x, y) {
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

    // Join the synthesized and expected indices by explicit substitutions.
    // Keep named families in the motives, even when their applications
    // simplify to a product. Replay must type-check each intermediate step.
    pub(super) fn transport_laws(&self, value: &Term, got: &Term, want: &Term) -> Option<Term> {
        if got == want
            || got.metas()
            || want.metas()
            || !self.globals.contains_key("sym")
            || self.defeq(got, want)
        {
            return None;
        }
        let (op, pull) = if self.predicate(got) || self.predicate(want) {
            ("rewrite", "#index.pullProof")
        } else {
            ("transport", "#index.pull")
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
                self.globals.get(pull)?;
                back.push(call(pull, [c("Nat"), from, to, family(ctx), proof]));
            }
            if self.defeq(&left, &right) {
                return Some(back.into_iter().rev().fold(result, |x, f| f.app(x)));
            }
        }
        None
    }

    pub(super) fn rewrite(&self, op: &str, args: &[Term]) -> Option<Term> {
        let [x, y] = args else {
            return None;
        };
        self.arithmetic_laws
            .iter()
            .find_map(|law| Some(law.apply(op, x, y)?.1))
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use naktam_core::compact::SUCC;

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
    fn export_uses_only_the_replay_environments_arithmetic_contracts() {
        let mut base = arithmetic(OPERATIONS);
        let empty = program("").unwrap();
        let mut staged = arithmetic(OPERATIONS);
        staged.enable_arithmetic(&program(LAWS).unwrap()).unwrap();
        // The same operation names and bodies exist in both environments.
        // Even a valid contract in the proposal must not enable a shortcut.
        let export = base.kernel().recheck(&staged.submission(&empty)).unwrap();
        assert!(export.integers.is_empty());
        base.enable_arithmetic(&program(LAWS).unwrap()).unwrap();
        staged.steps = None;
        let export = base.kernel().recheck(&staged.submission(&empty)).unwrap();
        assert_eq!(export.integers.len(), Integer::ALL.len());
        for op in Integer::ALL {
            assert_eq!(export.integers[op.name()], op);
            assert!(export.definitions[op.name()].references_global("recNat"));
        }
    }

    #[test]
    fn constructor_contracts_must_be_definitional_linear_and_exhaustive() {
        let env = arithmetic(OPERATIONS);
        let missing = &STEPS[STEPS.find("addSucc :").unwrap()..];
        let overlapping = format!("{STEPS}\nagain : (n : Nat) -> n + 0 === n\nagain = n => Refl");
        let repeated = STEPS.replace(
            "(x : Nat) -> x + 0 === x",
            "(x : Nat) -> NatSucc x - NatSucc x === x - x",
        );
        let reflexive = STEPS.replace("x + 0 === x", "x + 0 === x + 0");
        let inductive = format!("{STEPS}\n{LAWS}");
        for source in [missing, &overlapping, &repeated, &reflexive, &inductive] {
            let p = program(source).unwrap();
            // Each variant is valid as an ordinary library, not as computation.
            env.checked_library(&p).unwrap();
            assert!(check_steps(&env, &p).is_err());
        }
        assert!(!env.compact_enabled());
    }

    #[test]
    fn replay_instantiates_checked_steps_simultaneously_without_exporting_proofs() {
        let mut env = arithmetic(OPERATIONS);
        // A convertible but syntactically different RHS distinguishes the
        // compiled step from a hardcoded implementation of addition.
        let alternate = STEPS.replace("NatSucc (x + y)", "NatSucc ((x + y) + 0)");
        let steps = check_steps(&env, &program(&alternate).unwrap()).unwrap();
        let (i, j) = steps.test_successor_binders("+").unwrap();
        let x = Local(j, "outer".into());
        let y = Local(i, "inner".into());
        env.steps = Some(steps.into());
        let replay = env
            .kernel()
            .recheck_library(&env.submission(&program("").unwrap()))
            .unwrap();
        let step =
            replay
                .integer("+")
                .unwrap()
                .constructor_step(&replay, &x, &c(SUCC).app(y.clone()));
        let sum = call("+", [x, y]);
        assert_eq!(step, Some(c(SUCC).app(call("+", [sum, Nat(0u8.into())]))));
        assert!(!replay.globals.contains_key("addSucc"));
        assert!(!replay.defs.contains_key("addSucc"));
        assert!(replay.compact_enabled());
        assert!(!replay.has_rewrites());
    }

    #[test]
    fn compact_layouts_reject_a_different_divisor_obligation() {
        let mut env = arithmetic(&OPERATIONS.replace("n === 0", "n === 1"));
        let err = env.enable_arithmetic(&program(LAWS).unwrap()).unwrap_err();
        assert!(err.to_string().contains("layout"), "{err:#}");
        assert!(!env.compact_enabled());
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
            assert!(env.arithmetic_laws.is_empty());
            assert!(!env.compact_enabled());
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
        assert!(env.arithmetic_laws.is_empty());
        assert!(!env.compact_enabled());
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
        assert!(env.arithmetic_laws.is_empty());
        assert!(!env.compact_enabled());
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
