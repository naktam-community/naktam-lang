use naktam_verify::{Verified, verify};

fn check(src: &str) -> anyhow::Result<Verified> {
    verify(naktam_db::compile(src.into(), vec![])?)
}
fn eval(src: &str) -> String {
    naktam_eval::evaluate(&check(src).unwrap()).unwrap()
}

#[test]
fn diagnostics_select_the_written_token() {
    for (src, token, message) in [
        ("main = 1 >>= f", ">>=", "_>>=_"),
        (
            "!{ N = \"Std/Nat.nk\" }\nmain = 1 N.>>> f",
            ">>>",
            "does not export `_>>>_`",
        ),
        ("main = 1 < 2 < 3", "<", "parentheses"),
        ("main = a & b =<< c", "=<<", "parentheses"),
        ("main = (1 +)", ")", "right operand"),
        ("main = (+)", "+", "left operand"),
        ("main = _/_ 2 0", "0", "cannot establish evidence"),
    ] {
        let err = naktam_verify::diagnostics(check(src).unwrap_err());
        let start = src.rfind(token).unwrap();
        assert_eq!(err[0].span, Some(start..start + token.len()), "{src}");
        assert!(err[0].message.contains(message), "{src}: {err:?}");
    }
}

#[test]
fn ordinary_bindings_shadow_only_the_selected_name() {
    let src = r#"!{ N = "Std/Nat.nk", { _+_ = sum } = "Std/Nat.nk" }
_+_ : Nat -> Nat -> Nat
_+_ = x => y => x * y
main = {
  before = 3 + 4;
  _+_ = _+_ 2;
  after = _+_ 5;
  _+_ = _-_;
  [before, after, 4 + 3, 3 N.+ 4, N._+_ 1 2, foldList sum 0 [2, 3]]
}"#;
    assert_eq!(eval(src), "[12, 10, 1, 7, 3, 5]");
    assert_eq!(eval("main = { _+_ = _&&_; True + False }"), "False");
    assert!(check("_+_ = _*_\nwrong : 2 + 3 === 5\nwrong = Refl").is_err());
}

#[test]
fn checked_arithmetic_and_relations() {
    let src = r#"!{ E = "Std/Equality.nk" }
same : (n : Nat) -> _===_ (n + 0) n
same = n => Refl
qualified : 1 E.=== 1
qualified = Refl
positive : _>_ 4 2
positive = evidence
equal : Nat -> Nat -> Prop
equal = _===_
proof : equal 2 2
proof = Refl
isTwo = _==_ 2
main = [isTwo (_/_ 5 2), _!=_ [1] [2], 2 ^ 3 ^ 2 == 512, 2 - 9 == 0]"#;
    assert_eq!(eval(src), "[True, True, True, True]");
    for src in [
        "main = _/_ 3 0",
        "main = 3 / 0",
        "_===_ = _==_",
        "main = { _===_ = _==_; 0 === 0 }",
        "{ _===_ = _==_ }",
    ] {
        assert!(check(src).is_err(), "{src}");
    }
}

#[test]
fn checked_functions_and_lenses() {
    assert_eq!(
        eval(include_str!("../../../examples/Operators.nk")),
        "Just 9"
    );
    assert_eq!(
        eval(
            r#"!{ { _?~_, _^._, Lens } = "Std/Lens.nk", {...} = "Std/Function.nk" }
field : Lens (Maybe Nat) (Maybe Nat)
field = { get = id, set = const }
main = (Nothing & field ?~ ((_+_ 1 <<< _*_ 2) 4)) ^. field"#
        ),
        "Just 9"
    );
}

#[test]
fn scoped_dictionaries_and_monad_operators() {
    assert_eq!(
        eval(
            r#"!{ F = "Std/Functor.nk" }
main = _+_ 1 F.<$> Just 2"#
        ),
        "Just 3"
    );
    let src = r#"!{ { _<$>_, _<&>_ } = "Std/Functor.nk", A = "Std/Applicative.nk",
  { _>>=_, _>>_, _=<<_, _>=>_, _<=<_ } = "Std/Monad.nk" }
next : Nat -> Maybe Nat
next = x => Just (x + 1)
main = {
  xs = _+_ <$> [1, 2] A.<*> [10];
  ys = xs <&> _*_ 2;
  first = [3] A.<* [4];
  last = [3] A.*> [4];
  a = Just 0 >> Just 1 >>= next;
  b = next =<< Just 1;
  c = (next >=> next) 0;
  d = (next <=< next) 0;
  e = { x <- Just 1; next x };
  { xs, ys, first, last, same = a == b && b == c && c == d && d == e }
}"#;
    assert_eq!(
        eval(src),
        "{ first = [3], last = [4], same = True, xs = [11, 12], ys = [22, 24] }"
    );
    assert_eq!(
        eval(
            r#"!{ N = "Std/Numeric.nk" }
main = { bits : N.Semiring Bool = N.bits.semiring; True N.+ True }"#
        ),
        "False"
    );
}

#[test]
fn boolean_branches_skip_discarded_graph_arguments() {
    for test in [
        "True || rhs",
        "_||_ True rhs",
        "False && rhs",
        "_&&_ False rhs",
    ] {
        let src = format!(
            r#"!{{ B = "Std/Build.nk", Object = "Std/Object.nk" }}
make = (name : Text) => B.allocate evidence {{ name, system = "os", builder = "cmd", args = [] }}
use = (d : Object.ProducerRef) => True
main = {{ choice = {test}; pure {{ default = make "kept" }} }}"#
        )
        .replace("rhs", "(use (make \"skipped\"))");
        let graph = naktam_eval::graph(&check(&src).unwrap()).unwrap();
        assert_eq!(graph.nodes.len(), 1, "{test}");
        assert_eq!(graph.nodes[0].name, "kept");
    }
}
