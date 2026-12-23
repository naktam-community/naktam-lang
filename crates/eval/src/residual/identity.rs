//! Give residual environment keys stable local names. Source binder numbers
//! depend on the linked modules, including declarations this image never uses.
//! Function indexes, constants and externally populated capture slots keep
//! their meaning. This only renames keys consistently throughout one image.
use super::{Expr, Helper, Program};
use std::collections::BTreeMap;

pub(super) fn program(product: u64, mut functions: Vec<Expr>, input_slots: usize) -> Program {
    fn visit(expr: &mut Expr, names: &mut BTreeMap<u64, u64>, inputs: u64) {
        let Expr::Call(helper, args) = expr else {
            return;
        };
        if matches!(helper, Helper::Lambda | Helper::Lookup | Helper::Extend) {
            let Expr::Word(id) = &mut args[1] else {
                unreachable!("residual environment key must be a literal");
            };
            if *id >= inputs {
                let next = inputs + names.len() as u64;
                *id = *names.entry(*id).or_insert(next);
            }
        }
        for arg in args {
            visit(arg, names, inputs);
        }
    }
    let mut names = BTreeMap::new();
    for function in &mut functions {
        visit(function, &mut names, input_slots as u64);
    }
    Program { product, functions }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Expr::{Call, Env, Word};

    fn sample(id: u64) -> Vec<Expr> {
        vec![
            Call(Helper::Lambda, vec![Env, Word(id), Word(9), Word(1)]),
            Call(
                Helper::Extend,
                vec![Env, Word(id), Call(Helper::Lookup, vec![Env, Word(0)])],
            ),
            Call(Helper::Lookup, vec![Env, Word(id)]),
            Call(Helper::Global, vec![Word(id)]),
        ]
    }

    #[test]
    fn only_environment_keys_are_renamed() {
        let p = program(5, sample(812), 2);
        assert_eq!(p.product, 5);
        let expected = vec![
            Call(Helper::Lambda, vec![Env, Word(2), Word(9), Word(1)]),
            Call(
                Helper::Extend,
                vec![Env, Word(2), Call(Helper::Lookup, vec![Env, Word(0)])],
            ),
            Call(Helper::Lookup, vec![Env, Word(2)]),
            Call(Helper::Global, vec![Word(812)]),
        ];
        assert_eq!(format!("{:?}", p.functions), format!("{expected:?}"));
    }

    #[test]
    fn consistent_renaming_is_independent_of_source_numbers() {
        let mut a = sample(391);
        let mut b = sample(2048);
        a.pop();
        b.pop();
        assert_eq!(
            format!("{:?}", program(2, a, 0)),
            format!("{:?}", program(2, b, 0)),
        );
    }
}
