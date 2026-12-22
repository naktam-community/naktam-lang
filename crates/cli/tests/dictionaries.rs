use naktam_db::{Database, Workspace, link};
use naktam_verify::{analyze, verify};

fn eval(src: &str) -> String {
    naktam_eval::evaluate(&verify(naktam_db::compile(src.into(), vec![]).unwrap()).unwrap())
        .unwrap()
}
fn reject(src: &str, part: &str) {
    let err = verify(naktam_db::compile(src.into(), vec![]).unwrap())
        .unwrap_err()
        .to_string();
    assert!(err.contains(part), "{src}\n{err}");
}
const INTERFACE: &str = r#"Equal : Type -> Type
Equal = a => { equal : a -> a -> Bool }
same : {a : Type} -> ?{eq : Equal a} -> a -> a -> Bool
same = x => y => eq.equal x y
"#;
const DEFAULT: &str = "nat : Equal Nat\nnat = { equal = x => y => x == y }\n";

#[test]
fn automatic_requirements_keep_proofs_and_runtime_arguments_separate() {
    let src = format!(
        "{INTERFACE}{DEFAULT}{}",
        r#"
one : ?{1 === 1} -> Nat
one = 1
check : (n : Nat) -> ?{positive : n > 0} -> ?{eq : Equal Nat} -> Bool
check = n => eq.equal (divide n n) one
main = [check 2, check 2 ?{evidence} ?{{ equal = x => y => False }}, same {{1}} {{1}}]"#
    );
    assert_eq!(eval(&src), "[True, False, True]");
    reject(
        &src.replace("check 2 ?", "check 0 ?"),
        "cannot establish evidence",
    );
    reject(
        &src.replace("check 2,", "check 2 ?{nat},"),
        "Type mismatch: expected 2 > 0",
    );
    reject(
        &src.replace("check 2,", "check 2 ?{evidence} ?{nat} ?{nat},"),
        "no automatic parameter",
    );
    for ty in ["Nat", "Text", "Build Drv", "{ x : Nat }"] {
        reject(
            &format!("bad : ?{{{ty}}} -> Nat\nbad = 1"),
            "proposition or a named record interface",
        );
    }
}

#[test]
fn omitted_requirements_and_evidence_use_the_same_resolution() {
    let src = format!(
        "{INTERFACE}{DEFAULT}{}",
        r#"
test : ?{eq : Equal Nat} -> (x : Nat) -> ?{x === 1} -> Bool
test = x => eq.equal x 1
main = {
  chosen : Equal Nat = { equal = x => y => False };
  direct = { impl : Equal Nat = evidence; impl };
  [test 1, test ?{evidence} 1 ?{evidence}, test ?{nat} 1 ?{Refl}, direct.equal 1 1]
}"#
    );
    assert_eq!(eval(&src), "[False, False, True, False]");
    reject(
        &src.replace("1 ?{Refl}", "2 ?{Refl}"),
        "cannot establish evidence",
    );
    reject(&src.replace("test 1,", "test 1 ?{nat},"), "Type mismatch");
    reject(
        &format!("{INTERFACE}main : Equal Nat\nmain = evidence"),
        "no implementation",
    );
    reject(
        &format!(
            "{INTERFACE}{DEFAULT}other : Equal Nat\nother = nat\nmain : Equal Nat\nmain = evidence"
        ),
        "ambiguous implementation",
    );
    assert_eq!(
        eval("main = { impl : Monad Maybe = evidence; pure ?{impl} 4 }"),
        "Just 4"
    );
    assert_eq!(eval("main = pure ?{evidence} 4"), eval("main = pure 4"));
    reject(
        "!{ M = \"Std/Monad.nk\" }\nmain = M.pure ?{evidence} 4",
        "cannot determine",
    );
}

#[test]
fn lexical_parameters_locals_and_prerequisites() {
    assert_eq!(
        eval(include_str!("../../../examples/monads/Equal.nk")),
        "[False, True, False, True, False]"
    );
    let src = format!(
        "{INTERFACE}{DEFAULT}{}",
        r#"
other : Equal Nat
other = { equal = x => y => False }
local : ?{Equal Nat} -> Bool
local = same 1 1
main = [local ?{nat}, local ?{other}, same ?{other} 1 1]"#
    );
    assert_eq!(eval(&src), "[True, False, False]");
    reject(
        &src.replace("same ?{other} 1 1", "same 1 1"),
        "ambiguous implementation of Equal Nat",
    );
    reject(
        &format!("{INTERFACE}{DEFAULT}main = same ?{{nat}} True True"),
        "Type mismatch",
    );
}

#[test]
fn nearer_blocks_shadow_but_siblings_are_ambiguous() {
    let locals = r#"main = {
  outer : Equal Nat = { equal = x => y => False };
  a = same 1 1;
  b = { inner : Equal Nat = { equal = x => y => True }; same 1 1 };
  [a,b,same 1 1]
}"#;
    assert_eq!(
        eval(&format!("{INTERFACE}{DEFAULT}{locals}")),
        "[False, True, False]"
    );
    reject(
        &format!(
            "{INTERFACE}{DEFAULT}main = {{ a : Equal Nat = nat; b : Equal Nat = nat; same 1 1 }}"
        ),
        "ambiguous implementation",
    );
}

#[test]
fn nominal_heads_no_guessing_cycles_and_failed_candidates() {
    let wrong = "Different : Type -> Type\nDifferent = a => { equal : a -> a -> Bool }\nwrong : Different Nat\nwrong = { equal = x => y => False }\n";
    reject(
        &format!("{INTERFACE}{wrong}main = same 1 1"),
        "no implementation of Equal Nat",
    );
    reject(
        &format!("{INTERFACE}{DEFAULT}main = same [] []"),
        "cannot determine",
    );
    let looped = "loop : ?{Equal Nat} -> Equal Nat\nloop = { equal = x => y => True }\n";
    reject(
        &format!("{INTERFACE}{looped}main = same 1 2"),
        "recursive dictionary",
    );
    let blocked = "blocked : ?{Equal Text} -> Equal Nat\nblocked = { equal = x => y => False }\n";
    reject(
        &format!("{INTERFACE}{blocked}main = same 1 1"),
        "blocked requires Equal Text",
    );
    assert_eq!(
        eval(&format!("{INTERFACE}{blocked}{DEFAULT}main = same 1 1")),
        "True"
    );
    reject(
        "bad : Type\nbad = { method : {a : Type} -> a -> a }",
        "small types",
    );
}

#[test]
fn direct_imports_not_link_order_or_transitive_visibility() {
    let mut db = Database::default();
    let ws = Workspace::new(&db, Default::default());
    ws.put(
        &mut db,
        "Eq.nk".into(),
        format!("{INTERFACE}{{ Equal = Equal, same = same }}"),
        vec![],
    );
    for (name, body) in [("Exact", "x == y"), ("Never", "False")] {
        ws.put(
            &mut db,
            format!("{name}.nk"),
            format!(
                r#"!{{ E = "Eq.nk" }}
impl : E.Equal Nat
impl = {{ equal = x => y => {body} }}
{{ impl = impl }}"#
            ),
            vec![],
        );
    }
    ws.put(
        &mut db,
        "Bridge.nk".into(),
        "!{ N = \"Never.nk\" }\nx = 1".into(),
        vec![],
    );
    let mut check = |imports: &str, body: &str| {
        let root = ws.put(
            &mut db,
            "Root.nk".into(),
            format!(
                r#"!{{ E = "Eq.nk", {imports} }}
{body}"#
            ),
            vec![],
        );
        link(&db, ws, root)
            .verify()
            .and_then(|p| naktam_eval::evaluate(&p))
    };
    let use_eq = "main = E.same 2 2";
    assert!(
        check("B = \"Bridge.nk\"", use_eq)
            .unwrap_err()
            .to_string()
            .contains("no implementation")
    );
    assert_eq!(
        check("X = \"Exact.nk\", B = \"Bridge.nk\"", use_eq).unwrap(),
        "True"
    );
    for imports in [
        "N = \"Never.nk\", X = \"Exact.nk\"",
        "X = \"Exact.nk\", N = \"Never.nk\"",
    ] {
        let err = check(imports, use_eq).unwrap_err().to_string();
        assert!(err.contains("Exact.impl, Never.impl"), "{err}");
        assert_eq!(
            check(imports, "main = E.same ?{N.impl} 1 1").unwrap(),
            "False"
        );
        assert_eq!(
            check(
                imports,
                "own : E.Equal Nat\nown = X.impl\nmain = E.same 1 1"
            )
            .unwrap(),
            "True"
        );
    }
}

#[test]
fn applicative_traversal_preserves_shape_and_effect_order() {
    assert_eq!(
        eval(include_str!("../../../examples/monads/Traversal.nk")),
        "[Valid 10, Invalid 2, Valid 0]"
    );
    let src = r#"!{ T = "Std/Traversable.nk" }
empty : List Nat
empty = []
missing : Maybe (List Nat)
missing = Nothing
main = { choices = T.sequence [[1,2],[3,4]], fail = T.sequence [Just 1, Nothing],
         absent = T.sequence missing, ok = T.traverse Just empty }"#;
    assert_eq!(
        eval(src),
        "{ absent = [Nothing], choices = [[1, 3], [1, 4], [2, 3], [2, 4]], fail = Nothing, ok = Just [] }"
    );
    let state = include_str!("../../../examples/monads/State.nk")
        .replace("Std/Monad.nk", "Std/Traversable.nk");
    assert_eq!(eval(&state), "{ state = 10, value = [7, 8, 9] }");
    assert_eq!(
        eval(
            r#"!{ T = "Std/Traversable.nk" }
main = T.traverse (x => pure ?{buildMonad} (x + 1)) [1,2]"#
        ),
        "[2, 3]"
    );
}

#[test]
fn foldable_selects_the_monoid_without_defaulting_nat() {
    let src = r#"!{ D = "Std/Foldable.nk", A = "Std/Algebra.nk" }
none : Maybe Nat
none = Nothing
main = {
  digits = D.foldLeft (acc => x => acc * 10 + x) 0 [1,2,3];
  local : A.Monoid Nat = A.product;
  [digits, D.fold ?{A.sum} [2,3], D.fold [2,3], D.fold none,
   D.foldMap NatSucc (Just 7), A.combine 4 5, D.length (D.fold [[1],[2,3]])]
}"#;
    assert_eq!(eval(src), "[123, 5, 6, 1, 8, 20, 3]");
    reject(
        &src.replace("local : A.Monoid Nat = A.product;", ""),
        "ambiguous implementation of Std.Algebra.Monoid Nat",
    );
}

#[test]
fn proofs_apply_to_open_inputs_and_the_selected_dictionary() {
    let src = r#"!{ P = "Std/Laws.nk", N = "Std/NatLaws.nk", A = "Std/Algebra.nk",
    F = "Std/Functor.nk", Fn = "Std/Function.nk", T = "Std/Traversable.nk",
    I = "Std/Identity.nk", L = "Std/List.nk" }
identity : {a : Type} -> (xs : List a) -> F.map Fn.id xs === xs
identity = xs => P.listMapIdentity xs
traversal : {a : Type} -> (xs : List a) -> T.traverse I.Id xs === I.Id xs
traversal = xs => P.listTraverseIdentity xs
assoc : {a : Type} -> A.Associative ((xs : List a) => L.append xs)
assoc = P.appendAssociative
flipMul : (x : Nat) -> (y : Nat) -> x * y === y * x
flipMul = N.productCommutative
flipAdd : (x : Nat) -> (y : Nat) -> x + y === y + x
flipAdd = N.sumCommutative
main = I.run (T.traverse I.Id [1,2,3])"#;
    assert_eq!(eval(src), "[1, 2, 3]");
    reject(
        r#"!{ F = "Std/Functor.nk", P = "Std/Laws.nk" }
drop : F.Functor Maybe
drop = a => b => { map = f => v => Nothing }
bad : P.MapIdentity Maybe
bad = P.maybeMapIdentity"#,
        "Type mismatch",
    );
}

#[test]
fn higher_kinded_traversal_and_checked_laws() {
    assert_eq!(
        eval(include_str!("../../../examples/monads/Maybe.nk")),
        "[Nothing, Just \"1\"]"
    );
    assert_eq!(
        eval(include_str!("../../../examples/monads/State.nk")),
        "{ state = 10, value = [7, 8, 9] }"
    );
    let state = include_str!("../../../examples/monads/State.nk")
        .split("main =")
        .next()
        .unwrap();
    assert_eq!(
        eval(&format!("{state}main = M.traverse put [5,6] 7")),
        "{ state = 6, value = [7, 5] }"
    );
    assert_eq!(
        eval(&format!("{state}main = M.pure ?{{stateMonad}} 6 7")),
        "{ state = 7, value = 6 }"
    );
    assert_eq!(
        eval("Job : Type\nJob = Build Nat\nf : Job\nf = pure 4\nmain = { n <- f; pure n }"),
        "4"
    );
    let src = r#"!{ M = "Std/Monad.nk" }
main = M.traverse (x => Just (x+1)) [1,2,3]"#;
    assert_eq!(eval(src), "Just [2, 3, 4]");
    reject(&src.replace("Just", "pure"), "cannot determine");
    assert_eq!(
        eval(&src.replace("Just", "pure ?{buildMonad}")),
        "[2, 3, 4]"
    );
    assert_eq!(
        eval("main = { n : Nat <- Nothing; pure (n + 1) }"),
        "Nothing"
    );
    assert_eq!(eval("main = pure ?{maybeMonad} 4"), "Just 4");
    reject(
        "!{ M = \"Std/Monad.nk\" }\nmain = M.pure 2",
        "cannot determine",
    );
}

#[test]
fn blocks_have_sequential_scope_and_never_lift_or_mix() {
    assert_eq!(
        eval("main = { x = 1; x <- Just (x+1); x = x + 1; _ <- Just 0; _ <- Just 1; pure x; }"),
        "Just 3"
    );
    assert_eq!(
        eval("main = { m = Just 1; x <- m; more = { y <- Just x; pure y }; pure more }"),
        "Just Just 1"
    );
    for (src, err) in [
        ("main = { _ <- Just 1; pure _ }", "Unknown identifier `_`"),
        ("main = { x <- Just x; pure x }", "Unknown identifier `x`"),
        (
            "main = { x <- Just y; y = 2; pure x }",
            "Unknown identifier `y`",
        ),
        ("main = { x <- Just 1; x + 1 }", "explicit `pure`"),
        ("main = { x <- 1; pure x }", "expects a computation"),
        ("main = { x : Text <- Just 1; pure x }", "annotation"),
        (
            "main = { x <- Just 1; y <- failBuild \"bad\"; pure x }",
            "same constructor",
        ),
    ] {
        reject(src, err);
    }
}

#[test]
fn editor_exposes_selected_dictionary_and_result_not_generated_binders() {
    let src = "main = { x <- Just 2; pure x }";
    let report = analyze(&naktam_db::compile(src.into(), vec![]).unwrap());
    assert!(report.errors.is_empty());
    let find = |text: &str| {
        report
            .info
            .iter()
            .find(|i| &src[i.span.clone()] == text)
            .unwrap()
    };
    assert_eq!(find("x").ty, "Nat");
    assert_eq!(find("Just 2").ty, "Maybe Nat");
    assert!(find("<-").ty.contains("Monad Maybe via maybeMonad"));
    assert_eq!(find("<-").definition, None);
    let src = include_str!("../../../examples/monads/Equal.nk");
    let report = analyze(&naktam_db::compile(src.into(), vec![]).unwrap());
    assert!(
        report
            .info
            .iter()
            .any(|i| i.ty.contains("listEqual") && i.ty.contains("natEqual"))
    );
}
