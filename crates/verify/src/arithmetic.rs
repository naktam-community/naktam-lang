//! Check integer definitions and rewrite laws with the shortcuts disabled.
use super::*;
use anyhow::{Context, Result as Checked, ensure};
use naktam_core::compact::{QUOTIENT, SUCC, calculate, quotient};
use naktam_elab::resolve::Resolver;
use num_bigint::BigUint;
use std::borrow::Cow;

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
        let (op @ ("+" | "-" | "*"), [x, y]) = lhs.named() else {
            return None;
        };
        if **domain != c("Nat") || carrier != domain.as_ref() {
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

// Only the fixed bootstrap contracts can supply computational steps. No
// pattern trees, proof search, or propositional rewrites enter conversion.
pub(super) struct Steps {
    binary: BTreeMap<String, Vec<Step>>,
}
struct Step {
    inputs: [Input; 2],
    result: Term,
}

#[derive(Clone, Copy)]
enum Input {
    Any(Id),
    Zero,
    Succ(Id),
}
impl Input {
    fn read(t: &Term, variables: &mut BTreeSet<Id>) -> Checked<Self> {
        let (i, input) = match t {
            Local(i, _) => (i, Self::Any(*i)),
            Nat(n) if *n == BigUint::default() => return Ok(Self::Zero),
            _ if let (SUCC, [Local(i, _)]) = t.named() => (i, Self::Succ(*i)),
            _ => anyhow::bail!("invalid constructor input {t}"),
        };
        ensure!(variables.insert(*i), "repeated parameter: {t}");
        Ok(input)
    }

    fn bind<'a>(&self, env: &impl Normalize, t: &'a Term) -> Option<(Id, Cow<'a, Term>)> {
        match self {
            Self::Any(i) => Some((*i, Cow::Borrowed(t))),
            // Zero binds nothing. ID zero never occurs in a checked RHS.
            Self::Zero if matches!(t, Nat(n) if *n == BigUint::default()) => {
                Some((0, Cow::Borrowed(t)))
            }
            Self::Zero => None,
            Self::Succ(i) => {
                let (SUCC, args) = env.constructor(t, None)? else {
                    return None;
                };
                let pred = match args {
                    Cow::Borrowed([x]) => Cow::Borrowed(x),
                    Cow::Owned(mut xs) if xs.len() == 1 => Cow::Owned(xs.pop()?),
                    _ => return None,
                };
                Some((*i, pred))
            }
        }
    }
}

impl Steps {
    fn check(env: &Checker, contracts: &Program) -> Checked<Self> {
        ensure!(!env.compact_enabled(), "arithmetic already enabled");
        let verified = env.checked_library(contracts).context("invalid equation")?;
        let mut binary: BTreeMap<String, Vec<Step>> = BTreeMap::new();
        for (name, ty) in &verified.signatures {
            let (params, goal) = inductive::peel(ty.clone());
            let (lhs, rhs) = verified.computation(name, &goal, "Nat")?;
            let (op, args) = lhs.named();
            let mut variables = BTreeSet::new();
            let inputs = args
                .iter()
                .map(|t| Input::read(t, &mut variables))
                .collect::<Checked<Vec<_>>>()?;
            let inputs = match (op, inputs.as_slice()) {
                ("+" | "-" | "*", [x, y]) => [*x, *y],
                (QUOTIENT, [x, Input::Any(_), Input::Any(_), y]) => [*x, *y],
                _ => anyhow::bail!("invalid equation head: {name}"),
            };
            ensure!(
                variables.len() == params.len()
                    && !rhs.any(&|t| match t {
                        Local(i, _) => !variables.contains(i),
                        Const(n) => !matches!(n.as_str(), "+" | "-" | "*" | SUCC | QUOTIENT),
                        Nat(_) | App(..) => false,
                        _ => true,
                    }),
                "invalid template: {name}"
            );
            binary.entry(op.into()).or_default().push(Step {
                inputs,
                result: rhs.clone(),
            });
        }
        // Flat linear inputs: the four constructor pairs exhaust all cases.
        // The quotient splits on dividend and countdown, not divisor or proof.
        for op in ["+", "-", "*", QUOTIENT] {
            let cases = binary.get(op).context("missing constructor equations")?;
            let values = [Nat(0u8.into()), Nat(1u8.into())];
            for x in &values {
                for y in &values {
                    let count = cases
                        .iter()
                        .filter(|s| {
                            s.inputs[0].bind(env, x).is_some() && s.inputs[1].bind(env, y).is_some()
                        })
                        .count();
                    ensure!(count == 1, "missing or overlapping equation for {op}");
                }
            }
        }
        // Countdowns are checked for the literal bridge only.
        binary.remove(QUOTIENT);
        Ok(Self { binary })
    }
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
        self.check_layouts(
            &resolve(include_str!("integer-layouts.nk"))?,
            &["+", "-", "*", QUOTIENT],
        )?;
        let steps = Steps::check(self, &program(STEPS)?)?;
        let checked = self.checked_library(laws)?;
        // Validate every alias before modifying the environment. Only
        // the signatures of checked proofs, never their bodies, escape.
        let mut interface = self.kernel();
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
impl<T: Normalize> Integers for T {}
pub(super) trait Integers: Normalize {
    // The same constructor equations checked above, keeping the recursive
    // result named rather than exposing the entire recursor in an open index.
    fn constructor_step(&self, op: &str, x: &Term, y: &Term) -> Option<Term> {
        // Simultaneous substitution: the contract and the caller can use
        // the very same IDs. Never descend into a substituted operand.
        fn instantiate(t: &Term, args: &[(Id, Cow<'_, Term>); 2]) -> Term {
            if let Local(i, _) = t {
                return args
                    .iter()
                    .find(|(j, _)| i == j)
                    .expect("checked input variable")
                    .1
                    .as_ref()
                    .clone();
            }
            t.map_children(|child| instantiate(child, args))
        }
        self.steps
            .as_ref()?
            .binary
            .get(op)?
            .iter()
            .find_map(|step| {
                let args = [step.inputs[0].bind(self, x)?, step.inputs[1].bind(self, y)?];
                Some(instantiate(&step.result, &args))
            })
    }

    // Keep a neutral application compact when unfolding would expand a
    // literal offset, factor or dividend.
    fn integer(&self, op: &str, args: &[Term]) -> Option<Term> {
        self.compact_enabled().then_some(())?;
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
        let neutral = || call(op, [x.clone(), y.clone()]);
        match (op, y) {
            ("+", Nat(b)) if *b != BigUint::default() => Some(neutral()),
            ("*", Nat(b)) if b > &1u8.into() => Some(neutral()),
            _ => None,
        }
    }

    // Inversion, coverage and constructor views must not assume anything
    // about addition while the definitions and proofs are being checked.
    fn offset<'a>(&self, t: &'a Term) -> Option<(&'a Term, &'a BigUint)> {
        match t.named() {
            ("+", [x, Nat(k)]) if self.compact_enabled() => Some((x, k)),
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
            assert!(Steps::check(&env, &p).is_err());
        }
        assert!(!env.compact_enabled());
    }

    #[test]
    fn replay_instantiates_checked_steps_simultaneously_without_exporting_proofs() {
        let mut env = arithmetic(OPERATIONS);
        // A convertible but syntactically different RHS distinguishes the
        // compiled step from a hardcoded implementation of addition.
        let alternate = STEPS.replace("NatSucc (x + y)", "NatSucc ((x + y) + 0)");
        let steps = Steps::check(&env, &program(&alternate).unwrap()).unwrap();
        let (i, j) = steps.binary["+"]
            .iter()
            .find_map(|step| match step.inputs {
                [Input::Any(i), Input::Succ(j)] => Some((i, j)),
                _ => None,
            })
            .unwrap();
        let x = Local(j, "outer".into());
        let y = Local(i, "inner".into());
        env.steps = Some(steps.into());
        let replay = env
            .kernel()
            .recheck_library(&env.submission(&program("").unwrap()))
            .unwrap();
        let step = replay.constructor_step("+", &x, &c(SUCC).app(y.clone()));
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
