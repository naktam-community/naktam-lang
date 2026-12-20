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
    op: String,
    pattern: Pattern,
    returns_zero: bool,
}

impl Law {
    fn read(ty: &Term) -> Option<Self> {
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
            ensure!(self.defeq(&lhs, &rhs), "invalid equation: {lhs} = {rhs}");
        }
        let checked = self.checked_library(laws)?;
        let mut rules = vec![];
        for item in &laws.items {
            if let ItemKind::Def(name, _) = &item.kind {
                let ty = &checked.globals[name].ty;
                rules.push(
                    Law::read(ty).ok_or_else(|| anyhow::anyhow!("invalid law `{name}`: {ty}"))?,
                );
            }
        }
        self.arithmetic_laws = Some(rules);
        Ok(())
    }

    // None delegates to the checked body. Keep a neutral application compact
    // when unfolding would expand a literal offset, factor or dividend.
    pub(super) fn integer(&self, op: &str, args: &[Term]) -> Option<Term> {
        let rules = self.arithmetic_laws.as_ref()?;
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
        if let Some(value) = rules.iter().find_map(|law| law.reduce(op, x, y)) {
            return Some(value);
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
        assert_eq!(env.nf(&sub), Nat(0u8.into()));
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
        assert_eq!(env.nf(&call("+", [Nat(0u8.into()), x.clone()])), x);
    }
}
