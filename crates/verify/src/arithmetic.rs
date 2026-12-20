//! Check integer definitions and rewrite laws with the shortcuts disabled.
use super::*;
use anyhow::{Result as Checked, ensure};
use naktam_core::compact::{SUCC, calculate};
use naktam_elab::resolve::Resolver;
use num_bigint::BigUint;

fn resolve(source: &str) -> Checked<naktam_syntax::File> {
    let mut file = naktam_syntax::parse(source)?;
    let names = [
        ("add", "+"),
        ("subtract", "-"),
        ("multiply", "*"),
        ("quotient", "#nat.quotient"),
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

pub(super) static NATURALS: LazyLock<Program> =
    LazyLock::new(|| program(include_str!("naturals.nk")).expect("natural operations"));

impl Checker {
    pub(super) fn arithmetic(&mut self) -> Checked<()> {
        *self = self.checked_library(&NATURALS)?;
        self.enable_arithmetic(&program(include_str!("natural-laws.nk"))?)?;
        self.assume(&resolve(include_str!("arithmetic.nk"))?);
        Ok(())
    }

    // The right-successor equations are definitional. Check them on rigid
    // variables, not a sample of machine integers. The other rewrites need
    // induction; recheck their proofs and require the precise statements.
    fn enable_arithmetic(&mut self, laws: &Program) -> Checked<()> {
        ensure!(!self.compact_arithmetic, "arithmetic already enabled");
        let binary = arrow(c("Nat"), arrow(c("Nat"), c("Nat")));
        for op in ["+", "-", "*"] {
            ensure!(
                self.globals
                    .get(op)
                    .is_some_and(|b| self.defeq(&b.ty, &binary)),
                "invalid `{op}` signature"
            );
        }
        let i = self.id();
        let x = Local(i, "x".into());
        let y = Local(self.id(), "y".into());
        let z = Nat(0u8.into());
        let succ = |n: &Term| c(SUCC).app(n.clone());
        let bin = |op, x: &Term, y: &Term| call(op, [x.clone(), y.clone()]);
        for (lhs, rhs) in [
            (bin("+", &x, &z), x.clone()),
            (bin("+", &x, &succ(&y)), succ(&bin("+", &x, &y))),
            (bin("*", &x, &z), z.clone()),
            (bin("*", &x, &succ(&y)), bin("+", &bin("*", &x, &y), &x)),
            (bin("-", &z, &y), z.clone()),
            (bin("-", &succ(&x), &succ(&y)), bin("-", &x, &y)),
        ] {
            ensure!(self.defeq(&lhs, &rhs), "invalid equation: {lhs} = {rhs}");
        }
        let checked = self.checked_library(laws)?;
        for (name, lhs, rhs) in [
            ("zeroAdd", bin("+", &z, &x), &x),
            ("zeroMultiply", bin("*", &z, &x), &z),
            ("subtractZero", bin("-", &x, &z), &x),
            ("subtractSelf", bin("-", &x, &x), &z),
        ] {
            let equation = call("=", [c("Nat"), lhs, rhs.clone()]);
            let ty = Pi(
                Mode::Explicit,
                i,
                "x".into(),
                Box::new(c("Nat")),
                Box::new(equation),
            );
            ensure!(
                checked.defs.contains_key(name) && checked.defeq(&checked.globals[name].ty, &ty),
                "invalid law `{name}`"
            );
        }
        self.compact_arithmetic = true;
        Ok(())
    }

    // None delegates to the checked body, including at symbolic successors.
    // Keep a neutral application compact when unfolding would expand a
    // literal offset/factor or get stuck matching the second operand.
    pub(super) fn integer(&self, op: &str, x: &Term, y: &Term) -> Option<Term> {
        let zero = BigUint::default();
        let neutral = || call(op, [x.clone(), y.clone()]);
        Some(match (op, x, y) {
            (_, Nat(a), Nat(b)) => Nat(calculate(op, a, b)?),
            ("+", Nat(a), _) if a == &zero => y.clone(),
            ("*", Nat(a), _) if a == &zero => Nat(zero),
            ("-", _, Nat(b)) if b == &zero => x.clone(),
            ("-", _, _) if x == y => Nat(zero),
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
            ("+", [x, Nat(k)]) if self.compact_arithmetic => Some((x, k)),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const OPERATIONS: &str = include_str!("naturals.nk");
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
        ] {
            let mut env = arithmetic(&OPERATIONS.replace(from, to));
            let err = env.enable_arithmetic(&program(LAWS).unwrap()).unwrap_err();
            assert!(err.to_string().contains("invalid equation"), "{err:#}");
            assert!(!env.compact_arithmetic);
        }
    }

    #[test]
    fn rewrite_laws_cannot_assume_themselves_or_prove_unrelated_equations() {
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
        let other = LAWS.replace("x - x === 0", "0 - x === 0");
        let err = env
            .enable_arithmetic(&program(&other).unwrap())
            .unwrap_err();
        assert!(
            err.to_string().contains("invalid law `subtractSelf`"),
            "{err:#}"
        );
        assert!(!env.compact_arithmetic);
        env.enable_arithmetic(&program(LAWS).unwrap()).unwrap();
        assert!(env.offset(&plus_one).is_some());
        assert_eq!(env.nf(&sub), Nat(0u8.into()));
    }
}
