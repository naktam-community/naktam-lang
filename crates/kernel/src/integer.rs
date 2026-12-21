use super::*;
use naktam_core::compact::{Integer, SUCC};
use num_bigint::BigUint;
use std::borrow::Cow;
// Only the fixed bootstrap contracts can supply computational steps. No
// pattern trees, proof search, or propositional rewrites enter conversion.
pub struct Steps {
    operations: BTreeMap<&'static str, Contract>,
}
pub struct Contract {
    op: Integer,
    binary: Vec<Step>,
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

    fn bind<'a>(&self, env: &State, t: &'a Term) -> Option<(Id, Cow<'a, Term>)> {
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
    /// Compile only equations already checked by ordinary replay and conversion.
    pub fn compile(
        env: &State,
        equations: impl IntoIterator<Item = (String, usize, Term, Term)>,
    ) -> Checked<Self> {
        ensure!(env.steps.is_none(), "arithmetic already enabled");
        let mut cases: BTreeMap<&str, Vec<Step>> = BTreeMap::new();
        for (name, arity, lhs, rhs) in equations {
            let (head, args) = lhs.named();
            let op =
                Integer::named(head).with_context(|| format!("invalid equation head: {name}"))?;
            let mut variables = BTreeSet::new();
            let inputs = args
                .iter()
                .map(|t| Input::read(t, &mut variables))
                .collect::<Checked<Vec<_>>>()?;
            let inputs = match (op, inputs.as_slice()) {
                (Integer::Quotient, [x, Input::Any(_), Input::Any(_), y]) => [*x, *y],
                (_, [x, y]) if op.arity() == 2 => [*x, *y],
                _ => anyhow::bail!("invalid equation head: {name}"),
            };
            ensure!(
                variables.len() == arity
                    && !rhs.any(&|t| match t {
                        Local(i, _) => !variables.contains(i),
                        Const(n) => n != SUCC && Integer::named(n).is_none(),
                        Nat(_) | App(..) => false,
                        _ => true,
                    }),
                "invalid template: {name}"
            );
            cases.entry(op.name()).or_default().push(Step {
                inputs,
                result: rhs,
            });
        }
        // Flat linear inputs: the four constructor pairs exhaust all cases.
        // The quotient splits on dividend and countdown, not divisor or proof.
        let mut operations = BTreeMap::new();
        for op in Integer::ALL {
            let cases = cases
                .remove(op.name())
                .context("missing constructor equations")?;
            let values = [Nat(0u8.into()), Nat(1u8.into())];
            for x in &values {
                for y in &values {
                    let count = cases
                        .iter()
                        .filter(|s| {
                            s.inputs[0].bind(env, x).is_some() && s.inputs[1].bind(env, y).is_some()
                        })
                        .count();
                    ensure!(count == 1, "missing or overlapping equation for {op:?}");
                }
            }
            // Countdown contracts justify only the literal operation. Never
            // instantiate their four-argument RHS with a binary substitution.
            let binary = if op.arity() == 2 { cases } else { vec![] };
            operations.insert(op.name(), Contract { op, binary });
        }
        Ok(Self { operations })
    }
}

impl Contract {
    pub fn literal(&self, args: &[Term]) -> Option<BigUint> {
        self.op.compute(args, |x| match x {
            Nat(n) => Some(n),
            _ => None,
        })
    }

    // Do not unroll a large offset or factor against a neutral operand.
    pub(super) fn open_step(&self, env: &State, args: &[Term]) -> Option<Term> {
        let [x, y] = args else { return None };
        match (self.op, y) {
            (Integer::Add, Nat(b)) if *b != BigUint::default() => None,
            (Integer::Multiply, Nat(b)) if b > &1u8.into() => None,
            _ => self.constructor_step(env, x, y),
        }
    }

    // The same constructor equations checked above, keeping the recursive
    // result named rather than exposing the entire recursor in an open index.
    pub fn constructor_step(&self, env: &State, x: &Term, y: &Term) -> Option<Term> {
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
        self.binary.iter().find_map(|step| {
            let args = [step.inputs[0].bind(env, x)?, step.inputs[1].bind(env, y)?];
            Some(instantiate(&step.result, &args))
        })
    }
}

impl State {
    pub fn integer(&self, name: &str) -> Option<&Contract> {
        self.steps.as_ref()?.operations.get(name)
    }

    pub fn integer_operations(&self) -> BTreeMap<&'static str, Integer> {
        self.steps
            .iter()
            .flat_map(|s| &s.operations)
            .map(|(&name, c)| (name, c.op))
            .collect()
    }

    // Inversion, coverage and constructor views must not assume anything
    // about addition while the definitions and proofs are being checked.
    pub fn offset<'a>(&self, t: &'a Term) -> Option<(&'a Term, &'a BigUint)> {
        match t.named() {
            ("+", [x, Nat(k)]) if self.steps.is_some() => Some((x, k)),
            _ => None,
        }
    }
}

#[cfg(feature = "test-support")]
impl Steps {
    pub fn test_successor_binders(&self, name: &str) -> Option<(Id, Id)> {
        self.operations[name]
            .binary
            .iter()
            .find_map(|s| match s.inputs {
                [Input::Any(i), Input::Succ(j)] => Some((i, j)),
                _ => None,
            })
    }
}
