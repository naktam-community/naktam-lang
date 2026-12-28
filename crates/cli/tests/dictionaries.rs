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
same : @{a : Type} -> ?{eq : Equal a} -> a -> a -> Bool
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
    for ty in ["Nat", "Text", "Build Object.ProducerRef", "{ x : Nat }"] {
        reject(
            &format!("!{{ Object = \"Std/Object.nk\" }}\nbad : ?{{{ty}}} -> Nat\nbad = 1"),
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
        eval("main = { impl : Monad Maybe = evidence; pure @{Maybe} ?{impl} 4 }"),
        "Just 4"
    );
    assert_eq!(
        eval("main = pure @{Build} ?{evidence} 4"),
        eval("main = pure 4")
    );
    reject(
        "!{ M = \"Std/Monad.nk\" }\nmain = M.pure 4",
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
main = [local ?{nat}, local ?{other}, same @{Nat} ?{other} 1 1]"#
    );
    assert_eq!(eval(&src), "[True, False, False]");
    reject(
        &src.replace("same @{Nat} ?{other} 1 1", "same 1 1"),
        "ambiguous implementation of Equal Nat",
    );
    reject(
        &format!("{INTERFACE}{DEFAULT}main = same @{{Bool}} ?{{nat}} True True"),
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
    // Resolution is delayed, but each request sees its own lexical scope.
    let shadow = locals.replace(
        "inner : Equal Nat = { equal = x => y => True }",
        "outer = 0",
    );
    assert_eq!(
        eval(&format!("{INTERFACE}{DEFAULT}{shadow}")),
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
fn dictionary_prerequisites_use_the_request_site_even_across_match_arms() {
    // The request is for Policy, not Equal. Its prerequisite must still
    // see the local Equal except where a plain annotation shadows it.
    let program = r#"Policy : Type
Policy = { answer : Bool }
policy : ?{eq : Equal Nat} -> Policy
policy = { answer = eq.equal 1 1 }
answer : ?{p : Policy} -> Bool
answer = p.answer
main = {
  outer : Equal Nat = { equal = x => y => False };
  before = answer;
  choose : Bool -> Bool = \{
    True => { outer : Nat = 9; answer };
    False => answer;
  };
  [before, choose True, choose False, answer]
}"#;
    assert_eq!(
        eval(&format!("{INTERFACE}{DEFAULT}{program}")),
        "[False, True, False, False]"
    );
    reject(
        &format!("{INTERFACE}{program}"),
        "no implementation of Equal Nat",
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
        "bad : Type\nbad = { method : @{a : Type} -> a -> a }",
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
    // The module supplies its exported instance even when no names are bound.
    assert_eq!(check(r#"_ = "Never.nk""#, use_eq).unwrap(), "False");
    assert_eq!(
        check(r#"{ impl = _ } = "Exact.nk""#, use_eq).unwrap(),
        "True"
    );
    let err = check(r#"_ = "Never.nk""#, "main = impl")
        .unwrap_err()
        .to_string();
    assert!(err.contains("Unknown identifier `impl`"), "{err}");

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
            check(imports, "main = E.same @{Nat} ?{N.impl} 1 1").unwrap(),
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
main = T.traverse (x => pure @{Build} ?{buildMonad} (x + 1)) [1,2]"#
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
  [digits, D.fold @{Nat} ?{A.sum} [2,3], D.fold [2,3], D.fold none,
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
identity : @{a : Type} -> (xs : List a) -> F.map Fn.id xs === xs
identity = xs => P.listMapIdentity xs
traversal : @{a : Type} -> (xs : List a) -> T.traverse I.Id xs === I.Id xs
traversal = xs => P.listTraverseIdentity xs
assoc : @{a : Type} -> A.Associative ((xs : List a) => L.append xs)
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
        eval(&format!(
            "{state}main = M.pure @{{State Nat}} ?{{stateMonad}} 6 7"
        )),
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
        eval(&src.replace("Just", "pure @{Build} ?{buildMonad}")),
        "[2, 3, 4]"
    );
    assert_eq!(
        eval("main = { n : Nat <- Nothing; pure (n + 1) }"),
        "Nothing"
    );
    assert_eq!(eval("main = pure @{Maybe} ?{maybeMonad} 4"), "Just 4");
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
fn nested_argument_mismatches_are_not_block_errors() {
    for src in [
        r#"main = { x <- Just (1 + "bad"); pure x }"#,
        r#"main = { x <- Just 1; pure (x + "bad") }"#,
    ] {
        let err = verify(naktam_db::compile(src.into(), vec![]).unwrap())
            .unwrap_err()
            .to_string();
        assert!(
            err.contains("Type mismatch: expected Nat, found Text"),
            "{err}"
        );
        assert!(!err.contains("expects a computation"), "{err}");
        assert!(!err.contains("use explicit `pure`"), "{err}");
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

#[test]
fn inductive_interfaces_use_scoped_values_not_synthesized_payloads() {
    let api = r#"Equal : Type -> Type
Equal ::= a => { MkEqual : (a -> a -> Bool) -> Equal a; }
run : @{a : Type} -> Equal a -> a -> a -> Bool
run = \{ MkEqual eq => eq; }
same : @{a : Type} -> ?{d : Equal a} -> a -> a -> Bool
same = run d
"#;
    reject(
        &format!("{api}main = same 1 2"),
        "no implementation of Equal Nat",
    );
    let src = format!(
        r#"{api}nat : Equal Nat
nat = MkEqual (x => y => x == y)
"#
    );
    assert_eq!(
        eval(&format!(
            r#"{src}main = {{
  before = same 1 1;
  local : Equal Nat = MkEqual (x => y => False);
  [before, same 1 1, same @{{Nat}} ?{{nat}} 1 1]
}}"#
        )),
        "[True, False, True]"
    );
    reject(
        &format!("{src}second : Equal Nat\nsecond = nat\nmain = same 1 1"),
        "ambiguous implementation",
    );
    reject(&format!("{src}main = same [] []"), "cannot determine");
}

#[test]
fn indexed_constructor_search_is_bounded_unambiguous_and_payload_free() {
    let src = r#"At : Text -> Type
At ::= {
  Left : At "a";
  Right : At "a";
  Step : At "a" -> At "b";
  Loop : At "loop" -> At "loop";
  Payload : Nat -> At "n";
}
f : (k : Text) -> ?{d : At k} -> Nat
f = k => 3
"#;
    for (label, error) in [
        ("a", "ambiguous implementation"),
        ("b", "ambiguous implementation"),
        ("loop", "recursive dictionary"),
        ("n", "no implementation"),
    ] {
        reject(&format!("{src}main = f \"{label}\""), error);
    }
    // A second way to reach "b" must not mask ambiguity inside Step.
    reject(
        &format!("{src}main = f \"b\"").replace("Step :", "Other : At \"b\"; Step :"),
        "ambiguous implementation",
    );
    assert_eq!(
        eval(&format!(
            r#"{src}choice : At "a"
choice = Right
main = [f "b", f "a" ?{{Left}}, f "n" ?{{Payload 2}}]"#
        )),
        "[3, 3, 3]"
    );
}

#[test]
fn only_directly_exported_constructors_are_candidates() {
    let mut db = Database::default();
    let ws = Workspace::new(&db, Default::default());
    ws.put(
        &mut db,
        "Paths.nk".into(),
        r#"At : Text -> Type
At ::= { Public : At "a"; Private : At "b"; }
{ At = At, Public = Public }"#
            .into(),
        vec![],
    );
    let mut run = |label: &str| {
        let root = ws.put(
            &mut db,
            "Root.nk".into(),
            format!(
                r#"!{{ P = "Paths.nk" }}
f : ?{{P.At "{label}"}} -> Nat
f = 1
main = f"#
            ),
            vec![],
        );
        link(&db, ws, root)
            .verify()
            .and_then(|p| naktam_eval::evaluate(&p))
    };
    assert_eq!(run("a").unwrap(), "1");
    assert!(
        run("b")
            .unwrap_err()
            .to_string()
            .contains("no implementation")
    );
}

#[test]
fn indexed_output_is_committed_only_after_a_unique_derivation() {
    let src = r#"Both ::= a => b => { PairOf : a -> b -> Both a b; }
Pick : Type -> Type -> Type
Pick ::= a => {
  Left : @{b : Type} -> Pick a (Both a b);
  Right : @{b : Type} -> Pick a (Both b a);
}
resolve : @{r : Type} -> @{a : Type} -> ?{d : Pick a r} -> r -> Pick a r
resolve = x => d
value = resolve (PairOf 1 True)
main = 0"#;
    reject(src, "Left, Right");
    for ty in ["Bool", "Nat"] {
        let signed = src.replace(
            "value =",
            &format!("value : Pick {ty} (Both Nat Bool)\nvalue ="),
        );
        assert_eq!(eval(&signed), "0");
    }
    reject(
        r#"Index : Type -> Type
Index ::= { Step : @{a : Type} -> Index (List a) -> Index a; }
f : ?{Index Nat} -> Nat
f = 3
main = f"#,
        "dictionary search depth or size exceeded",
    );
}

#[test]
fn compound_dictionary_outputs_follow_unique_indexed_prerequisites() {
    let src = r#"Decode : Type -> Type -> Type
Decode ::= result => { Decoder : @{input : Type} -> (input -> result) -> Decode result input; }
run : @{input : Type} -> @{result : Type} -> ?{d : Decode result input} -> input -> result
run = (\{ Decoder f => f; }) d
base : Decode Text Nat
base = Decoder (x => "ok")
step : @{a : Type} -> @{b : Type} -> ?{Decode b a} -> Decode (List b) (Maybe a)
step = Decoder (\{ Just x => [run x]; Nothing => []; })
"#;
    let main = "main = run (Just (Just 7))";
    assert_eq!(eval(&format!("{src}{main}")), r#"[["ok"]]"#);
    reject(&format!("{src}main = run (Just True)"), "no implementation");
    reject(
        &format!("{src}other : Decode Bool Nat\nother = Decoder (x => True)\n{main}"),
        "ambiguous implementation",
    );
}

#[test]
fn compound_dictionary_outputs_are_bounded_during_search() {
    // Each prerequisite is smaller, but the synthesized result doubles.
    let input = (0..12).fold("7".to_string(), |v, _| format!("(Just {v})"));
    reject(
        &format!(
            r#"Twin ::= a => b => {{ Twins : a -> b -> Twin a b; }}
Shape : Type -> Type -> Type
Shape ::= result => {{ Witness : @{{input : Type}} -> Shape result input; }}
base : Shape Nat Nat
base = Witness
step : @{{a : Type}} -> @{{b : Type}} -> ?{{Shape b a}} -> Shape (Twin b b) (Maybe a)
step = Witness
shape : @{{a : Type}} -> @{{b : Type}} -> ?{{d : Shape b a}} -> a -> Shape b a
shape = x => d
main = shape {input}"#
        ),
        "dictionary result size exceeded",
    );
}

#[test]
fn record_patterns_introduce_only_selected_local_fields() {
    let src = r#"name = 7
read : { name : Text, extra : Nat } -> Text
read = \{ { name } => name; }
main = { outer = name, inner = read { extra = 1, name = "demo" },
         sum = (\{ { x, y } => x + y; }) { x = 1, y = 2, z = 3 } }"#;
    assert_eq!(eval(src), r#"{ inner = "demo", outer = 7, sum = 3 }"#);
    let report = analyze(&naktam_db::compile(src.into(), vec![]).unwrap());
    assert!(report.errors.is_empty());
    let site = src.find("name }").unwrap();
    let use_site = src.find("name;").unwrap();
    assert!(report.info.iter().any(|info| info.span.start == use_site
        && info.ty == "Text"
        && info.definition == Some(site..site + 4)));
    reject(
        &src.replace("=> name;", "=> extra;"),
        "Unknown identifier `extra`",
    );
    reject(
        &src.replace("{ name }", "{ name, missing }"),
        "missing field `missing`",
    );
    reject(
        r"bad : Nat -> Nat
bad = \{ { x } => 0; }",
        "record pattern requires a record",
    );
    reject(
        r#"!{ Object = "Std/Object.nk" }
bad : Object.ProducerRef -> Text
bad = \{ { out } => out; }"#,
        "record pattern requires a record",
    );
}

#[test]
fn record_aliases_bind_only_leaves_and_keep_their_source_locations() {
    let src = r#"name = 4
read : { user : { name : Text }, visible : Bool } -> Text
read = \{ { user = { name = who }, visible = _ } => who; }
main = { outer = name, inner = read { user = { name = "demo" }, visible = True } }"#;
    assert_eq!(eval(src), r#"{ inner = "demo", outer = 4 }"#);
    let report = analyze(&naktam_db::compile(src.into(), vec![]).unwrap());
    let site = src.find("who }").unwrap();
    assert!(
        report
            .info
            .iter()
            .any(|info| info.span.start == src.find("who;").unwrap()
                && info.ty == "Text"
                && info.definition == Some(site..site + 3))
    );
    reject(
        &src.replace("=> who;", "=> user;"),
        "Unknown identifier `user`",
    );
    reject(
        &src.replace("visible = _", "visible = who"),
        "duplicate pattern variable `who`",
    );
    reject(
        &src.replace("visible = _", "absent = _"),
        "missing field `absent`",
    );
    reject(
        &src.replace("visible = _", "visible = { x }"),
        "record pattern requires a record",
    );
}

#[test]
fn hidden_record_patterns_do_not_skip_parameters_or_disable_search() {
    let src = [
        INTERFACE,
        DEFAULT,
        r#"
probe : @{a : Type} -> ?{Equal a} -> a -> List Bool
probe = @{_} => ?{{ equal }} => x => [equal x x, same x x]
getX = @{{ x } : { x : Nat }} => x
main = [probe 1, probe @{Nat} ?{{ equal = x => y => False }} 1, [getX @{{ x = 8 }} == 8]]"#,
    ]
    .concat();
    assert_eq!(eval(&src), "[[True, True], [False, False], [True]]");
    let renamed = src
        .replace("?{{ equal }}", "?{{ equal = test }}")
        .replace("[equal x x", "[test x x");
    assert_eq!(eval(&renamed), "[[True, True], [False, False], [True]]");
    assert_eq!(
        eval(
            "get = @{{ inner = { x = n } } : { inner : { x : Nat } }} => n\nmain = get @{{ inner = { x = 8 } }}"
        ),
        "8"
    );
    reject(&src.replace("@{_} => ", ""), "expected @{...}");
    reject(
        &src.replace("?{{ equal }}", "@{{ equal }}"),
        "expected ?{...}",
    );
    reject(
        "bad : ?{1 === 1} -> Nat\nbad = ?{{ x }} => x",
        "record pattern requires a record",
    );
}

#[test]
fn record_rest_opens_only_unselected_fields_and_only_in_the_current_arm() {
    let src = include_str!("../../../tests/record-rest.nk");
    assert_eq!(
        eval(src),
        "{ fifth = 3, first = Just 4, fourth = 7, second = 14, third = 8 }"
    );
    for (before, after, error) in [
        (
            "points * weight",
            "points * factor",
            "Unknown identifier `factor`",
        ),
        (
            "points * weight",
            "user.points * weight",
            "Unknown identifier `user`",
        ),
        ("{...} => fallback", "{...} => x", "Unknown identifier `x`"),
        (
            "factor = weight",
            "factor = bonus",
            "duplicate pattern variable `bonus`",
        ),
        (
            "item = Just {...}",
            "item = Just { x = fallback }",
            "duplicate pattern variable `fallback`",
        ),
        (
            "bonus : Nat",
            "points : Nat",
            "duplicate pattern variable `points`",
        ),
    ] {
        reject(&src.replace(before, after), error);
    }
    assert_eq!(
        eval(
            r"x = (\{ {...} => x; }) { x = 2 }
main = (\{ { x = y, ... } => x + y + z; }) { x = 3, z = 4 }"
        ),
        "9"
    );
}

#[test]
fn record_rest_requires_enumerable_record_labels() {
    for src in [
        r"bad : Nat -> Nat
bad = \{ {...} => 0; }",
        r"bad : @{r : Type} -> r -> Nat
bad = \{ {...} => 0; }",
        r"bad : ?{1 === 1} -> Nat
bad = ?{{...}} => 0",
        r"bad : KnownMap Nat [] -> Nat
bad = \{ {...} => 0; }",
    ] {
        reject(src, "`...` requires a record with statically known fields");
    }
    reject(
        r#"main = (\{ {...} => 0; }) (insert "not-a-name" 2 {})"#,
        "cannot bind field `not-a-name`",
    );
    assert_eq!(eval(r"main = (\{ {...} => 42; }) {}"), "42");
}

#[test]
fn record_rest_does_not_change_dictionary_search_or_capture_qualified_references() {
    let src = [
        INTERFACE,
        DEFAULT,
        r#"
probe : @{a : Type} -> ?{Equal a} -> a -> List Bool
probe = @{_} => ?{{...}} => x => [equal x x, same x x]
main = [probe 1, probe @{Nat} ?{{ equal = x => y => False }} 1]"#,
    ]
    .concat();
    assert_eq!(eval(&src), "[[True, True], [False, False]]");
    reject(&src.replace("@{_} => ", ""), "expected @{...}");
    let mut db = Database::default();
    let ws = Workspace::new(&db, Default::default());
    ws.put(
        &mut db,
        "Values.nk".into(),
        "n = 5\n{ n = n }".into(),
        vec![],
    );
    ws.put(
        &mut db,
        "Lib.nk".into(),
        r#"!{ V = "Values.nk" }
base = 10
n : { n : Nat } -> Nat
n = \{ {...} => n + V.n + base; }
{ n = n }"#
            .into(),
        vec![],
    );
    let root = ws.put(
        &mut db,
        "Root.nk".into(),
        r#"!{ L = "Lib.nk" }
main = L.n { n = 2 }"#
            .into(),
        vec![],
    );
    assert_eq!(
        naktam_eval::evaluate(&link(&db, ws, root).verify().unwrap()).unwrap(),
        "17"
    );
}

#[test]
fn record_rest_opens_polymorphic_methods_and_constant_fields_together() {
    let src = r"Class : Type -> Type
Class = a => { identity : a -> a, count : Nat }
impl : Class
impl = a => { identity = x => x, count = 2 }
f : ?{Class} -> { value : Nat, flag : Bool }
f = ?{{...}} => { value = identity count, flag = identity True }
main = f";
    assert_eq!(eval(src), "{ flag = True, value = 2 }");
}

#[test]
fn dictionary_patterns_specialize_each_method_at_each_use() {
    let src = r#"!{ F = "Std/Functor.nk" }
map : @{f : Type -> Type} -> ?{F.Functor f} -> @{a : Type} -> @{b : Type}
   -> (a -> b) -> f a -> f b
map = @{_} => ?{{ map }} => map
both : ?{F.Functor List} -> { ns : List Nat, bs : List Bool }
both = ?{{ map }} => { ns = map (x => x + 1) [2], bs = map (x => x) [True] }
step = ?{{ pure, bind } : Monad Maybe} => bind (pure True) (x => pure 4)
main = { first = map (x => x + 1) [4], second = both, third = step }"#;
    let expected = "{ first = [5], second = { bs = [True], ns = [3] }, third = Just 4 }";
    assert_eq!(eval(src), expected);
    let opened = src
        .replace("{ map }", "{...}")
        .replace("{ pure, bind }", "{...}");
    assert_eq!(eval(&opened), expected);
}

#[test]
fn concrete_rows_cross_module_boundaries_without_importing_a_reader() {
    let mut db = Database::default();
    let ws = Workspace::new(&db, Default::default());
    ws.put(
        &mut db,
        "Values.nk".into(),
        r#"!{ R = "Std/RecordGadt.nk" }
row = R.insert "name" "demo" R.empty
{ row = row }"#
            .into(),
        vec![],
    );
    let mut run = |imports: &str| {
        let root = ws.put(
            &mut db,
            "Root.nk".into(),
            format!(
                r#"!{{ V = "Values.nk"{imports} }}
view = key => row => 0
main = (\{{ {{ name }} => name; }}) V.row"#
            ),
            vec![],
        );
        link(&db, ws, root)
            .verify()
            .and_then(|p| naktam_eval::evaluate(&p))
    };
    assert_eq!(run("").unwrap(), r#""demo""#);
    assert_eq!(
        run(r#", Fields = "Std/RecordGadt.nk""#).unwrap(),
        r#""demo""#
    );
}

#[test]
fn producer_contracts_and_unified_persistence_are_checked() {
    let plain = r#"!{ P = "Std/Persist.nk", B = "Std/Build.nk" }
main = {
  message <- P.persist (pure "hello");
  numbers <- P.persist (pure [1, 2, 3]);
  pure { message = refStore message, numbers = refStore numbers }
}"#;
    let verified =
        naktam_verify::verify(naktam_db::compile(plain.into(), vec![]).unwrap()).unwrap();
    let graph = naktam_eval::evaluate(&verified).unwrap();
    assert!(graph.contains("message"));
    assert!(graph.contains("numbers"));

    let contract = r#"!{ Object = "Std/Object.nk", z : Object.ProducerRef = "z", P = "Std/Producer.nk", B = "Std/Build.nk" }
layout = {
  shared = P.field (P.outputs ["out", "dev"]) "shared" "out" B.directory;
  P.contract (P.field shared "headers" "dev" B.directory)
}
main = {
  z <- P.views (P.assume layout z);
  pure { default = z.drv, headers = refStore z.headers, shared = refStore z.shared }
}"#;
    let verified =
        naktam_verify::verify(naktam_db::compile(contract.into(), vec!["z".into()]).unwrap())
            .unwrap();
    let value = naktam_eval::evaluate(&verified).unwrap();
    assert!(value.contains("Selected"));

    reject(
        r#"!{ P = "Std/Producer.nk", B = "Std/Build.nk", Path = "Std/Path.nk" }
layout = P.contract (P.field (P.outputs ["out"]) "shared" "missing" B.directory)
main = layout"#,
        "cannot establish evidence",
    );
    let artifact = r#"!{ P = "Std/Persist.nk", B = "Std/Build.nk" }
main = {
  job = P.direct B.directory (u => B.pure (B.recipe "one" "test" "builder" []));
  result <- P.persist job;
  pure { default = result.drv, artifact = refStore result.product }
}"#;
    let verified =
        naktam_verify::verify(naktam_db::compile(artifact.into(), vec![]).unwrap()).unwrap();
    let graph = naktam_eval::evaluate(&verified).unwrap();
    assert_eq!(
        graph,
        r#"{ artifact = Selected { drv: Node(0), name: "out" }, default = Node(0) }"#
    );
    assert!(graph.contains("Selected"), "{graph}");

    reject(
        r#"!{ P = "Std/Persist.nk", B = "Std/Build.nk" }
main = P.persist (B.pure (x => x))"#,
        "cannot determine the computation type or dictionary",
    );
}

#[test]
fn nested_dictionary_visibility_uses_the_declaring_directory() {
    let mut db = Database::default();
    let ws = Workspace::new(&db, Default::default());
    ws.put(
        &mut db,
        "Math/Eq.nk".into(),
        format!("{INTERFACE}{{ Equal, same }}"),
        vec![],
    );
    ws.put(
        &mut db,
        "Math/Impl.nk".into(),
        format!("!{{ {{ Equal }} = \"Eq.nk\" }}\n{DEFAULT}{{ nat }}"),
        vec![],
    );
    ws.put(
        &mut db,
        "Math/Use.nk".into(),
        "!{ E = \"Eq.nk\", _ = \"Impl.nk\" }\nok = E.same 2 2\n{ ok }".into(),
        vec![],
    );
    let root = ws.put(
        &mut db,
        "main.nk".into(),
        "!{ U = \"Math/Use.nk\" }\nmain = U.ok".into(),
        vec![],
    );
    assert_eq!(
        naktam_eval::evaluate(&link(&db, ws, root).verify_reduced().unwrap()).unwrap(),
        "True"
    );
    root.edit(
        &mut db,
        "!{ U = \"Math/Use.nk\", E = \"Math/Eq.nk\" }\nmain = E.same 2 2".into(),
    );
    let err = link(&db, ws, root).verify().unwrap_err();
    assert!(err.to_string().contains("no implementation"), "{err}");
}

#[test]
fn recipe_evidence_crosses_module_boundaries() {
    let mut db = Database::default();
    let ws = Workspace::new(&db, Default::default());
    ws.put(
        &mut db,
        "Recipe.nk".into(),
        r#"!{ B = "Std/Build.nk" }
make = B.derive B.file
{ make }"#
            .into(),
        vec![],
    );
    let root = ws.put(
        &mut db,
        "Root.nk".into(),
        r#"!{ R = "Recipe.nk" }
vars = merge { FROM = "source" } { LABEL = "demo" }
main = R.make { name = "test", system = "os", builder = "cmd", args = [], env = vars }"#
            .into(),
        vec![],
    );
    let program = link(&db, ws, root).verify().unwrap();
    let graph = naktam_eval::graph(&program).unwrap();
    assert_eq!(graph.nodes.len(), 1);
    assert_eq!(graph.nodes[0].env.len(), 2);
}
