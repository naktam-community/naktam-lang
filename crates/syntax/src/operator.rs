//! Fixed surface notation. Implementations are ordinary names in scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Associativity {
    Left,
    Right,
    None,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Operator {
    pub symbol: &'static str,
    pub identifier: &'static str,
    pub precedence: u8,
    pub associativity: Associativity,
}

macro_rules! operators {
    ($($prec:literal $assoc:ident: $($op:literal),+;)+) => {
        pub static OPERATORS: &[Operator] = &[$($(Operator {
            symbol: $op,
            identifier: concat!("_", $op, "_"),
            precedence: $prec,
            associativity: Associativity::$assoc,
        },)+)+];
    };
}

operators! {
    9 Right: "<<<", ">>>";
    8 Left: "^.";
    8 Right: "^";
    7 Left: "*", "/";
    6 Left: "+", "-";
    4 None: "==", "!=", "<", "<=", ">", ">=", "===";
    4 Left: "<$>", "<*>", "<*", "*>";
    4 Right: ".~", "%~", "?~";
    3 Right: "&&";
    2 Right: "||";
    1 Left: ">>=", ">>", "<&>", "&";
    1 Right: "=<<", ">=>", "<=<";
    0 Right: "$";
}

pub fn by_symbol(s: &str) -> Option<&'static Operator> {
    OPERATORS.iter().find(|op| op.symbol == s)
}

pub fn by_identifier(s: &str) -> Option<&'static Operator> {
    OPERATORS.iter().find(|op| op.identifier == s)
}

pub(crate) fn prefix(s: &str) -> Option<&'static str> {
    OPERATORS
        .iter()
        .map(|op| {
            if s.starts_with('_') {
                op.identifier
            } else {
                op.symbol
            }
        })
        .filter(|name| s.starts_with(name))
        .max_by_key(|name| name.len())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Expr, ExprKind::*, ItemKind, parse};

    fn tree(e: &Expr) -> String {
        match &e.kind {
            Var(n) => n.clone(),
            Field(q, k) => format!("{}.{k}", tree(q)),
            App(f, x) => format!("({} {})", tree(f), tree(x)),
            _ => panic!("{e:?}"),
        }
    }

    fn expression(src: &str) -> Result<String, crate::Diagnostic> {
        let src = format!("test = {src}");
        let f = parse(&src)?;
        assert_eq!(f.tree.to_string(), src);
        let ItemKind::Def(_, e) = &f.items[0].kind else {
            unreachable!()
        };
        Ok(tree(e))
    }

    #[test]
    fn names_and_qualified_spelling_round_trip() {
        for op in OPERATORS {
            let (s, n) = (op.symbol, op.identifier);
            assert!(std::ptr::eq(by_identifier(n).unwrap(), op));
            assert!(std::ptr::eq(by_symbol(s).unwrap(), op));
            for q in ["", "M."] {
                assert_eq!(
                    expression(&format!("x {q}{s} y")).unwrap(),
                    expression(&format!("{q}{n} x y")).unwrap()
                );
            }
            let src = format!(
                "!{{ {{ {n} = other }} = \"Lib.nk\" }}\n{n} = other\nx = {{ {n} = other; fold {n} ({n} a) }}\n{{ {n} }}"
            );
            assert_eq!(parse(&src).unwrap().tree.to_string(), src);
        }
    }

    #[test]
    fn every_fixity_pair() {
        for a in OPERATORS {
            for b in OPERATORS {
                let lhs = format!("f x M.{} y", a.symbol);
                let rhs = format!("y {} g z", b.symbol);
                let src = format!("{lhs} {} g z", b.symbol);
                let left = expression(&format!("({lhs}) {} g z", b.symbol)).unwrap();
                let right = expression(&format!("f x M.{} ({rhs})", a.symbol)).unwrap();
                if a.precedence == b.precedence
                    && (a.associativity != b.associativity
                        || a.associativity == Associativity::None)
                {
                    assert!(
                        expression(&src)
                            .unwrap_err()
                            .message
                            .contains("parentheses"),
                        "{src}"
                    );
                } else {
                    let left_first = a.precedence > b.precedence
                        || a.precedence == b.precedence && a.associativity == Associativity::Left;
                    assert_eq!(
                        expression(&src).unwrap(),
                        if left_first { left } else { right },
                        "{src}"
                    );
                }
            }
        }
        for bad in [
            "x M .+ y",
            "x M. + y",
            "(+) x y",
            "x +",
            "x %% y",
            "x <- y",
            "x == f y + z < a",
        ] {
            assert!(expression(bad).is_err(), "{bad}");
        }
    }
}
