//! Programs that previously passed verification despite a false conclusion or a
//! non-decreasing recursive call. Require a checker error, not a parse error.
use naktam_verify::{diagnostics, verify};

fn reject(src: &str, message: &str) {
    let program = naktam_db::compile(src.into(), vec![]).unwrap();
    let errors = diagnostics(verify(program).expect_err(src));
    assert!(
        errors
            .iter()
            .any(|e| e.span.is_some() && e.message.contains(message)),
        "{src}\n{errors:?}"
    );
}
fn eval(src: &str) -> String {
    let verified = verify(naktam_db::compile(src.into(), vec![]).unwrap()).unwrap();
    naktam_eval::evaluate(&verified).unwrap()
}

#[test]
fn nested_uses_of_one_family_bind_independent_variables() {
    let src = r"For : (Nat -> Prop) -> Prop
For = p => (n : Nat) -> p n
both : For (x => For (y => x === y))
both = x => y => Refl
main = 1";
    reject(src, "cannot establish evidence");
    assert_eq!(eval(&src.replace("x === y", "x === x")), "1");
}

#[test]
fn equality_retains_its_carrier_during_inference() {
    let src = r#"fake : @{p : 1 === 0} -> (p === p) -> 1 === 0
fake = eq => p
ok : 1 === 1
ok = Refl
ok2 : ok === ok
ok2 = Refl
bad : 1 === 0
bad = fake ok2
main = 1"#;
    reject(
        src,
        "expected equality over (1 = 0), found equality over (1 = 1)",
    );
    assert_eq!(eval(&src.replace("1 === 0", "1 === 1")), "1");
}

#[test]
fn a_stuck_nested_pattern_cannot_fall_through() {
    let src = r#"choose : Maybe Bool -> Nat
choose = \{ Just True => 1; _ => 0; }
p : choose (Just ([1] == [1])) === 0
p = Refl
main = choose (Just ([1] == [1]))"#;
    reject(src, "cannot establish evidence");
    assert_eq!(eval(&src.replace("=== 0", "=== 1")), "1");
}

#[test]
fn subtraction_does_not_determine_a_hidden_index() {
    let src = r#"Tag : Nat -> Type
Tag ::= { Mk : @{n : Nat} -> (x : Nat) -> (x === n) -> Tag (n - 1); }
get : (k : Nat) -> Tag (k - 1) -> Sigma Nat (x => x === k)
get = k => \{ Mk x p => Pair x p; }
eq : 1 === 1
eq = Refl
w = get 0 (Mk 1 eq)
bad : 1 === 0
bad = snd w
main = fst w"#;
    reject(src, "does not match");
    let good = src
        .replace("- 1", "+ 1")
        .replace("get 0", "get 1")
        .replace("1 === 0", "1 === 1");
    assert_eq!(eval(&good), "1");
}

#[test]
fn inferred_binders_cannot_impersonate_a_smaller_field() {
    let src = r#"D ::= { Z : D; S : D -> D; }
f : D -> @{x : D} -> (x === x) -> Nat
f = \{ Z => p => 0; S x => p => f x p; }
main = 1"#;
    reject(src, "does not decrease");
    assert_eq!(
        eval(&src.replace("S x => p => f x", "S y => p => f y")),
        "1"
    );
}

#[test]
fn equal_results_do_not_determine_function_or_record_domains() {
    for src in [
        r#"refl : (n : Nat) -> n === n
refl = n => Refl
fake : @{p : 1 === 0} -> @{f : (1 === 0) -> Nat} -> (f p === f p) -> 1 === 0
fake = eq => p
bad : (g : Nat -> Nat) -> 1 === 0
bad = g => fake (refl (g 1))"#,
        r#"fake : @{r : {x : Nat, p : 1 === 0}} -> (r.x === r.x) -> 1 === 0
fake = eq => r.p
refl : (n : Nat) -> n === n
refl = n => Refl
bad : (r : {x : Nat}) -> 1 === 0
bad = r => fake (refl r.x)"#,
    ] {
        reject(src, "Type mismatch");
    }
}

#[test]
fn recursion_can_follow_nested_recursive_children_but_not_other_fields() {
    let src = r#"Tree ::= { Leaf : Nat -> Tree; Node : Tree -> Tree -> Tree; }
left : Tree -> Nat
left = \{ Leaf n => n; Node (Leaf n) _ => n; Node (Node x _) _ => left x; }
main = left (Node (Node (Leaf 5) (Leaf 4)) (Leaf 2))"#;
    assert_eq!(eval(src), "5");
    reject(
        r#"Tree ::= a => { Leaf : a -> Tree a; Node : Tree a -> Tree a -> Tree a; }
f : Tree (Tree Nat) -> Nat
f = \{ Leaf t => f (Leaf t); Node x y => f x; }"#,
        "does not decrease",
    );
}

#[test]
fn embedded_matches_cannot_inspect_proofs_or_use_them_as_data() {
    reject(
        r"bad : (p : Prop) -> p -> Bool
bad = p => h => (\{ True => False; False => True; }) h",
        "not a constructor of p",
    );
    reject(
        r"Dec : Prop -> Type
Dec ::= p => { Yes : p -> Dec p; No : Dec p; }
bad : (p : Prop) -> Dec p -> Nat
bad = p => d => (\{ Yes h => h; No => 0; }) d",
        "Type mismatch: expected Nat, found p",
    );
}

#[test]
fn constructor_fields_cannot_encode_a_small_universe() {
    let reject_large = |src: &str| {
        reject(src, "cannot lower matching lambda in `decode`");
    };
    let src = r"Box ::= { Pack : Type -> Box; }
decode : Box -> Type
decode = \{ Pack a => a; }";
    reject_large(src);
    reject_large(
        &src.replace("Box -> Type", "Box -> Nat -> Type")
            .replace("a => a;", "a => n => a;"),
    );
    reject_large(
        r"Box ::= { Pack : Type -> Box; }
decode : Maybe Box -> Type
decode = \{ Just (Pack a) => a; Nothing => Nat; }",
    );

    // An already determined type index is not an existential field.
    let allowed = r"Box ::= { Pack : Type -> Box; }
ignore : Box -> Nat
ignore = \{ Pack _ => 7; }
Tagged : Type -> Type
Tagged ::= { Tag : @{a : Type} -> a -> Tagged a; }
code : (a : Type) -> Tagged a -> Type
code = a => \{ Tag _ => a; }
x : code Nat (Tag 3)
x = ignore (Pack Box)
main = x";
    assert_eq!(eval(allowed), "7");
}

#[test]
fn hidden_slots_agree_in_structural_recursion_conversion_and_execution() {
    let src = r#"Tree ::= a => {
  Leaf : a -> Tree a;
  Step : @{b : Type} -> b -> Tree a -> Tree a;
}
walk : Tree Nat -> Nat
walk = \{ Leaf n => n; Step _ child => walk child; }
value = Step "hi" (Step 9 (Leaf 4))
check : walk value === 4
check = Refl
byFold : Tree Nat -> Nat
byFold = foldTree (n => n) (x => acc => acc)
checkFold : byFold value === 4
checkFold = Refl
main = [walk value, byFold value]"#;
    let v = verify(naktam_db::compile(src.into(), vec![]).unwrap()).unwrap();
    assert_eq!(v.layouts()["Step"], [false, false, true, true]);
    assert_eq!(v.recursors()["foldTree"].branches[1].1, [1]);
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "[4, 4]");
}

#[test]
fn computational_equality_agrees_with_evaluation_on_nested_values() {
    for (expr, want) in [
        ("[Just 1, Nothing] == [Just 1, Nothing]", "True"),
        ("[Just 1] == [Nothing]", "False"),
        ("Just [1] != Just [1, 2]", "True"),
        (r#"Just ["hi"] != Just ["hi"]"#, "False"),
        ("Just [True, False] != Just [False, True]", "True"),
        ("[Just True, Nothing] == [Just True, Nothing]", "True"),
    ] {
        let src = format!("p : ({expr}) === {want}\np = Refl\nmain = {expr}");
        assert_eq!(eval(&src), want);
    }
}

#[test]
fn text_comparison_distinguishes_proper_prefixes_and_preserves_context() {
    let src = r#"suffix = "🍵"
cases = ["" == "", "" == "a", "a" == "", "a" == "ab", "ab" == "a",
         "tea${suffix}" == "tea🍵", "🍵x" != "🍵y"]
ok : cases === [True, False, False, False, False, True, True]
ok = Refl
main = cases"#;
    assert_eq!(eval(src), "[True, False, False, False, False, True, True]");
    for comparison in [r#""" == cc.out"#, r#""a${cc.out}" == "b""#] {
        let src = format!(
            r#"!{{ Object = "Std/Object.nk", cc : Object.ProducerRef = "cc" }} main = {comparison}"#
        );
        let v = verify(naktam_db::compile(src, vec!["cc".into()]).unwrap()).unwrap();
        let err = naktam_eval::evaluate(&v).unwrap_err();
        assert!(format!("{err:#}").contains("context-free text"), "{err:#}");
    }
}

#[test]
fn natural_comparison_uses_both_truncated_differences() {
    let src = r"same : (n : Nat) -> (n == n) === True
same = n => Refl
big = 18446744073709551616000000000000000000000
cases = [0 == 0, big == big, big == 0, 0 == big, big != (big + 1)]
ok : cases === [True, True, False, False, True]
ok = Refl
main = cases";
    assert_eq!(eval(src), "[True, True, False, False, True]");
    reject(
        "wrong : (x : Nat) -> (y : Nat) -> (x == y) === False\nwrong = x => y => Refl",
        "cannot establish evidence",
    );
}

// Unqualified workers have no shortcut. Express the guard independently
// with the ordinary lazy Bool eliminator rather than the bundled match.
const LIST_COMPARISON: &str = concat!(
    include_str!("../../verify/src/compare.nk"),
    "\nlist : @{a : Type} -> (a -> a -> Bool) -> List a -> List a -> Bool\n",
    "list = eq => xs => ys => foldBool (pairs eq xs ys) False (sameLength xs ys)\n",
);

#[test]
fn compact_list_comparison_agrees_with_ordinary_recursion() {
    // An unqualified copy has no fast path. Compare both branches in
    // conversion and execution, including an explicit element test.
    let definitions = LIST_COMPARISON;
    let src = format!(
        r#"{definitions}
eq : Nat -> Nat -> Bool
eq = x => y => x == y
short : (x : Nat) -> list eq [x] [0, 1] === False
short = x => Refl
long : (x : Nat) -> ([0, 1] == [x]) === False
long = x => Refl
same : (xs : List Nat) -> (ys : List Nat) -> Bool
same = xs => ys => list eq xs ys == (xs == ys)
cases = [same [] [], same [1] [], same [] [1], same [1, 2] [1, 2], same [1, 2] [1, 3]]
ok : cases === [True, True, True, True, True]
ok = Refl
main = cases"#
    );
    assert_eq!(eval(&src), "[True, True, True, True, True]");
    let xs = (0..4100)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(",");
    assert_eq!(
        eval(&format!(
            "xs = [{xs}]\nok : (xs == xs) === True\nok = Refl\nmain = xs == xs"
        )),
        "True"
    );
    assert_eq!(
        eval("xs = foldNat [] (n => acc => listCons n acc) 10000\nmain = xs == xs"),
        "True"
    );
    reject("main = { x = 1 } == { x = 1 }", "computational equality");
}

#[test]
fn both_list_implementations_short_circuit_before_contextual_text() {
    let defs = LIST_COMPARISON;
    for test in ["xs == ys", "list (x => y => x == y) xs ys"] {
        let src = format!(
            r#"!{{ B = "Std/Build.nk" }}
{defs}
recipe = B.allocate evidence {{ name = "p", system = "os", builder = "x", args = [] }}
xs = [recipe.out]
ys = ["a", "b"]
main = {test}"#
        );
        assert_eq!(eval(&src), "False");
        // Even with equal lengths, only a matching prefix reaches recipe.out.
        assert_eq!(
            eval(&src.replace("[recipe.out]", r#"["x", recipe.out]"#)),
            "False"
        );
        for reaches_output in [
            src.replace(r#"["a", "b"]"#, r#"["a"]"#),
            src.replace("[recipe.out]", r#"["a", recipe.out]"#),
        ] {
            let v = verify(naktam_db::compile(reaches_output, vec![]).unwrap()).unwrap();
            let err = naktam_eval::evaluate(&v).unwrap_err();
            assert!(format!("{err:#}").contains("context-free text"), "{err:#}");
        }
    }
}

#[test]
fn all_evidence_specializes_only_the_given_predicate_and_elements() {
    let src = r#"pick : (p : Nat -> Prop) -> (x : Nat) -> (y : Nat) -> All p [x, y] -> p y
pick = p => x => y => both => evidence
subset : (ks : List Text) -> ?{Requires ["cc", "ld"] ks} -> Requires ["ld"] ks
subset = ks => evidence
same : (xs : List Text) -> (ks : List Text) ->
       Requires xs ks === All (k => Member k ks) xs
same = xs => ks => Refl
main = 1"#;
    assert_eq!(eval(src), "1");
    for bad in [
        src.replace("[x, y]", "[x]"),
        src.replace("All p [x, y]", "All (n => n === n) [x, y]"),
        src.replace(r#"Requires ["ld"] ks"#, r#"Requires ["ld"] []"#),
        src.replace(r#"Requires ["ld"] ks"#, r#"Requires ["as"] ks"#),
    ] {
        reject(&bad, "cannot establish evidence");
    }
}

#[test]
fn weak_order_follows_from_strict_order_or_equality_but_not_conversely() {
    let src = include_str!("../../../tests/order.nk");
    assert_eq!(eval(src), "1");
    for bad in [
        src.replace("(x > y) -> x >= y", "(x >= y) -> x > y"),
        src.replace("(x < y) -> x <= y", "(x < y) -> y <= x"),
        src.replace("(x === y) -> x <= y", "(x === y) -> x < y"),
    ] {
        reject(&bad, "cannot establish evidence");
    }
}

#[test]
fn reversed_orders_reuse_symbolic_evidence_and_checked_introductions() {
    let src = include_str!("../../../tests/order.nk");
    assert_eq!(eval(src), "1");
    for bad in [
        src.replace("y < x", "x < y"),
        src.replace("(x >= y)", "(y >= x)"),
        src.replace("0 === y - x", "0 === x - y"),
        src.replace("(x + y) * x", "(x + y) * y"),
    ] {
        reject(&bad, "cannot establish evidence");
    }
}

#[test]
fn order_evidence_and_symbolic_successor_equations_agree_with_execution() {
    let src = r#"plus : (x : Nat) -> (y : Nat) -> x + NatSucc y === NatSucc (x + y)
plus = x => y => Refl
times : (x : Nat) -> (y : Nat) -> x * NatSucc y === x * y + x
times = x => y => Refl
sub : (x : Nat) -> x - x === 0
sub = x => Refl
zeroLeast : (x : Nat) -> 0 <= x
zeroLeast = x => evidence
le : 3 <= 5
le = evidence
ge : 5 >= 3
ge = evidence
lt : 0 < 123456789012345678901234567890
lt = evidence
div : (x : Nat) -> (y : Nat) -> ?{x > 0} -> ?{y > 0} -> Nat
div = x => y => 120 / ((x + y) * y)
main = [div 2 3, 2 * NatSucc 3, 2 * 3 + 2, 2 + NatSucc 3, NatSucc (2 + 3), 3 - 3]"#;
    assert_eq!(eval(src), "[8, 8, 8, 6, 6, 0]");
    for bad in [
        src.replace("3 <= 5", "5 <= 3"),
        src.replace("5 >= 3", "3 >= 5"),
        src.replace("0 < 123456789012345678901234567890", "1 < 1"),
        src.replace("div 2 3", "div 2 0"),
        src.replace("?{y > 0} -> ", ""),
        src.replace("x * y + x", "x * y + y"),
    ] {
        reject(&bad, "cannot establish evidence");
    }
}

#[test]
fn equality_replay_does_not_resize_types_proofs_or_large_families() {
    let src = r#"types : (x : Type) -> (y : Type) -> (z : Type) -> (x === y) -> (z === y) -> x === z
types = x => y => z => xy => zy => evidence
proofs : (p : Prop) -> (x : p) -> (y : p) -> (z : p) -> (x === y) -> (z === y) -> x === z
proofs = p => x => y => z => xy => zy => evidence
large : (x : Nat -> Type) -> (y : Nat -> Type) -> (z : Nat -> Type) -> (x === y) -> (z === y) -> x === z
large = x => y => z => xy => zy => evidence
main = cast (types Nat Nat Nat Refl Refl) 9"#;
    assert_eq!(eval(src), "9");
    reject(
        &src.replace("(z === y)", "(x === y)"),
        "cannot establish evidence",
    );
}

#[test]
fn equality_chains_are_local_and_do_not_change_conversion() {
    let src = include_str!("../../../tests/equality.nk");
    assert_eq!(eval(src), "True");
    for bad in [
        src.replace("=> evidence", "=> Refl"),
        src.replace("(z === y)", "(y === x)"),
    ] {
        reject(&bad, "cannot establish evidence");
    }
    let hole = src.replace("=> evidence", "=> ?");
    let report = naktam_verify::analyze(&naktam_db::compile(hole, vec![]).unwrap());
    assert!(report.info.iter().any(|i| i.suggestions == ["evidence"]));
    let branches = r#"f : (x : Nat) -> (y : Nat) -> (z : Nat) -> (y === z) -> Maybe (Sigma Nat (n => x === y)) -> x === z
f = x => y => z => yz => \{ Just xy => { p = snd xy; evidence }; Nothing => evidence; }"#;
    let errors =
        diagnostics(verify(naktam_db::compile(branches.into(), vec![]).unwrap()).unwrap_err());
    assert_eq!(errors.len(), 1);
    let last = branches.rfind("evidence").unwrap();
    assert_eq!(
        errors[0].span,
        Some(last..last + "evidence".len()),
        "{errors:?}"
    );
}

#[test]
fn field_paths_preserve_the_key_and_type_and_insertion_requires_freshness() {
    let src = r#"!{ R = "Std/Record.nk" }
present : R.Has "count" Nat { count : Nat, label : Text }
present = evidence
absent : R.Fresh "other" ["count", "label"]
absent = Refl
keep : @{r : Type} -> R.Path "count" Nat r -> R.Path "count" Nat (R.Cell "label" Text r)
keep = p => R.There p
get : @{r : Type} -> ?{R.Has "count" Nat r} -> r -> Nat
get = r => r.count
add : @{ks : List Text} -> @{r : Type} -> ?{R.Path "count" Nat r} -> ?{R.Fresh "label" ks}
   -> R.Row ks r -> Nat
add = r => get (R.insert "label" "ok" r)
main = add { count = 42 }"#;
    assert_eq!(eval(src), "42");
    for bad in [
        src.replace("count : Nat", "other : Nat"),
        src.replace("count : Nat", "count : Text"),
        src.replace("main = add { count", "main = add { other"),
    ] {
        reject(&bad, "no implementation");
    }
    for bad in [
        src.replace("Fresh \"other\"", "Fresh \"count\""),
        src.replace("count = 42", "count = 42, label = 5"),
    ] {
        reject(&bad, "cannot establish evidence");
    }
    reject(
        &src.replace("keep = p => R.There p", "keep = p => R.Here"),
        "Type mismatch",
    );
    reject(
        r#"!{ R = "Std/Record.nk" }
bad : (ks : List Text) -> (k : Text) -> R.Fresh k ks
bad = ks => k => evidence"#,
        "cannot establish evidence",
    );
}

#[test]
fn a_stuck_alias_does_not_make_a_large_field_small() {
    // Exceed the unfolding limit. The type of each alias is still known.
    let mut aliases = String::from("U0 = Type\n");
    for i in 1..=110 {
        aliases.push_str(&format!("U{i} = U{}\n", i - 1));
    }
    for program in [
        "bad = { u : U110 }",
        "ignore : U110 -> Nat\nignore = t => { bad = { u = t }; 1 }",
    ] {
        let src = format!("{aliases}{program}\nmain = 3");
        reject(&src, "record fields must have small types");
        assert_eq!(eval(&src.replace("U0 = Type", "U0 = Nat")), "3");
    }
}

#[test]
fn a_stuck_family_application_is_still_a_small_type() {
    // Exposing By b turns R b into a stuck application of a matching
    // lambda, whose type cannot be synthesized from that head alone.
    let src = r"R : Bool -> Type
R = \{ True => Nat; False => Bool; }
By : Bool -> Type
By = b => List Nat -> R b
keep : (b : Bool) -> R b -> By b
keep = b => x => \{ ListNil => x; ListCons _ _ => x; }
use : (b : Bool) -> By b -> Nat
use = b => f => { r = { data = f [1] }; 7 }
main = use True (keep True 3)";
    assert_eq!(eval(src), "7");
}

#[test]
fn insert_enforces_the_same_universe_as_record_literals() {
    reject(r#"main = insert "ty" Nat { n = 1 }"#, "small types");
}

#[test]
fn function_valued_folds_reduce_before_trailing_arguments() {
    let src = r#"Bit ::= { On : Bit; Off : Bit; }
id = (x : Bool) => x
choose : Maybe Bool -> Nat
choose = \{ Just True => 1; _ => 0; }
a = choose (Just (foldNat id (n => f => f) 2 True))
b = choose (Just (foldList (x => f => f) id [0] True))
c = choose (Just (foldBit id id Off True))
proof : [a, b, c] === [1, 1, 1]
proof = Refl
main = [a, b, c]"#;
    assert_eq!(eval(src), "[1, 1, 1]");
    reject(
        &src.replace("[1, 1, 1]", "[0, 0, 0]"),
        "cannot establish evidence",
    );
}

#[test]
fn implicit_type_arguments_must_have_the_declared_sort() {
    // Unification can set a := (0 === 0) without noticing its sort is Prop.
    // The fully applied result is Nat, so checking the result alone misses it.
    let src = r#"discard : @{a : Type} -> a -> Nat
discard = x => 0
p : 0 === 0
p = Refl
main = discard p"#;
    reject(src, "expected Type, found Prop");
    let p = naktam_db::compile(src.into(), vec![]).unwrap();
    let report = naktam_verify::analyze(&p);
    let at = src.find("main").unwrap();
    assert_eq!(report.errors[0].span, Some(at..at + 4));
    assert_eq!(eval(&src.replace("discard p", "discard (0 === 0)")), "0");
}

#[test]
fn core_ascriptions_preserve_conversion_and_evaluation() {
    let src = r#"id = (n : Nat) => n
p : id === ((x : Nat) => x)
p = Refl
q : Type === Type
q = Refl
main = {
  apply = (f : Nat -> Nat) => f 4;
  n = apply id;
  xs = [[], [n]];
  \{ True => n; False => 0; } (xs == [[], [4]])
}"#;
    assert_eq!(eval(src), "4");
}

#[test]
fn repeated_indices_share_one_refinement_and_neutral_indices_still_need_coverage() {
    let src = r"Diag : Nat -> Nat -> Type
Diag ::= { Mark : (k : Nat) -> Diag k k; }
extract : (n : Nat) -> Diag n n -> Nat
extract = n => \{ Mark k => { p : k === n = Refl; k }; }
main = extract 7 (Mark 7)";
    assert_eq!(eval(src), "7");
    reject(&src.replace("Diag k k", "Diag k (k + 1)"), "does not match");
    let neutral = r"Mark : Nat -> Type
Mark ::= { Generic : @{n : Nat} -> Mark n; Other : @{k : Nat} -> Mark (k - 1); }
f : (n : Nat) -> Mark (n - 1) -> Nat
f = n => \{ Generic => 0; }
main = 1";
    reject(neutral, "non-exhaustive match");
    assert_eq!(eval(&neutral.replace("0; }", "0; _ => 1; }")), "1");
}

#[test]
fn record_patterns_require_full_coverage_and_check_every_field() {
    let src = include_str!("../../../tests/record-patterns.nk");
    assert_eq!(eval(src), "[8, 5, 0]");
    for arm in ["active = True", "active = False", "payload = Nothing"] {
        let incomplete = src
            .lines()
            .filter(|line| !line.contains(arm) || !line.contains("=>"))
            .collect::<Vec<_>>()
            .join("\n");
        reject(&incomplete, "non-exhaustive match");
    }
    reject(
        &src.replace("value = n", "missing = n"),
        "missing field `missing`",
    );
    reject(
        &src.replace("value = n", "value = False"),
        "not a constructor of Nat",
    );
    reject(
        &src.replace("value = n } }", "value = n }, fallback = n }"),
        "duplicate pattern variable `n`",
    );
    reject(
        &src.replace("=> fallback;", "=> n;"),
        "Unknown identifier `n`",
    );
}

#[test]
fn coverage_uses_the_executable_positions_of_nested_patterns() {
    let src = include_str!("../../../tests/coverage.nk");
    assert_eq!(eval(src), "[0, 1, 2, 3]");
    for arm in ["Pack False", "Nothing => 1", "Just False", "Just True"] {
        let incomplete = src
            .lines()
            .filter(|line| !(line.contains(arm) && line.contains("=>")))
            .collect::<Vec<_>>()
            .join("\n");
        reject(&incomplete, "non-exhaustive match");
    }
}

#[test]
fn hidden_evidence_tracks_the_actual_preceding_field() {
    let src = r"Pack ::= { Keep : (n : Nat) -> @{h : n > 0} -> (h === h) -> Pack; }
read : Pack -> Nat
read = \{ Keep n _ => 12 / n; }
pos : 3 > 0
pos = evidence
same : pos === pos
same = Refl
main = read (Keep 3 same)";
    assert_eq!(eval(src), "4");
    reject(
        &src.replace("12 / n", "12 / (n - 1)"),
        "cannot establish evidence",
    );
    reject(&src.replace("Keep 3", "Keep 0"), "Type mismatch");
}

#[test]
fn lowered_matches_select_only_the_requested_handler() {
    let src = r#"!{ B = "Std/Build.nk" }
recipe = B.allocate evidence { name = "p", system = "os", builder = "x", args = [] }
choose : Bool -> Bool
choose = \{ False => recipe.out == "bad"; True => True; }
main = choose True"#;
    let v = verify(naktam_db::compile(src.into(), vec![]).unwrap()).unwrap();
    assert!(v.definitions()["choose"].references_global("recBool"));
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "True");
    let v = verify(naktam_db::compile(src.replace("choose True", "choose False"), vec![]).unwrap())
        .unwrap();
    let err = naktam_eval::evaluate(&v).unwrap_err();
    assert!(format!("{err:#}").contains("context-free text"));
}

#[test]
fn unused_hypotheses_do_not_traverse_compact_inputs() {
    let src = r"pred : Nat -> Nat
pred = \{ NatSucc n => n; NatZero => 0; }
first : List Nat -> Nat
first = \{ ListNil => 0; ListCons x xs => x; }
large = 1000000000000000000000000000000
ok : pred large === 999999999999999999999999999999
ok = Refl
main = first [pred large, 0]";
    let v = verify(naktam_db::compile(src.into(), vec![]).unwrap()).unwrap();
    assert!(v.definitions()["pred"].references_global("recNat"));
    assert!(v.definitions()["first"].references_global("recList"));
    assert_eq!(
        naktam_eval::evaluate(&v).unwrap(),
        "999999999999999999999999999999"
    );
}

#[test]
fn compact_handlers_use_the_partially_applied_closure() {
    let src = r#"!{ B = "Std/Build.nk" }
recipe = B.allocate evidence { name = "p", system = "os", builder = "x", args = [] }
pick : Bool -> Nat -> Bool -> Bool
pick = flag => n => ih => flag
first : List Bool -> Bool
first = recList (xs => Bool) (recipe.out == "bad") (x => xs => ih => x)
main = [recNat (n => Bool) (recipe.out == "bad") (pick True) 3, first [True, False]]"#;
    assert_eq!(eval(src), "[True, True]");
    // Used hypotheses must still force the base. Iterators (unlike recursors)
    // do so even when their step ignores its argument.
    for changed in [
        src.replace("ih => flag", "ih => ih"),
        src.replace("ih => x", "ih => ih"),
        src.replace("recNat (n => Bool)", "iterNat")
            .replace("(pick True)", "(ih => True)"),
    ] {
        let verified = verify(naktam_db::compile(changed, vec![]).unwrap()).unwrap();
        let err = naktam_eval::evaluate(&verified).unwrap_err();
        assert!(format!("{err:#}").contains("context-free text"));
    }
}

#[test]
fn tree_handlers_skip_only_the_unused_child() {
    let src = r#"!{ B = "Std/Build.nk" }
Tree ::= { Bad : Tree; Good : Tree; Fork : Tree -> Tree -> Tree; }
recipe = B.allocate evidence { name = "p", system = "os", builder = "x", args = [] }
pick : Tree -> Bool
pick = recTree (t => Bool) (recipe.out == "bad") True (l => r => il => ir => il)
main = pick (Fork (Fork Good Bad) Bad)"#;
    assert_eq!(eval(src), "True");
    let right = src.replace("ir => il", "ir => ir");
    assert_eq!(
        eval(&right.replace("(Fork Good Bad) Bad", "Bad (Fork Bad Good)")),
        "True"
    );
    let verified = verify(naktam_db::compile(right, vec![]).unwrap()).unwrap();
    let err = naktam_eval::evaluate(&verified).unwrap_err();
    assert!(format!("{err:#}").contains("context-free text"));
}

#[test]
fn nested_descent_uses_checked_history_and_changing_arguments() {
    let src = include_str!("../../../tests/descent.nk");
    let v = verify(naktam_db::compile(src.into(), vec![]).unwrap()).unwrap();
    let route = &v.definitions()["route"];
    assert!(route.references_global("recTree"));
    assert!(!route.references_global("route"));
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "[12, 14, 29]");
}

#[test]
fn dependent_descendants_use_typed_history() {
    let src = include_str!("../../../tests/dependent-descent.nk");
    let v = verify(naktam_db::compile(src.into(), vec![]).unwrap()).unwrap();
    for (name, rec) in [("make", "recNat"), ("copy", "recD"), ("withProof", "recD")] {
        let body = &v.definitions()[name];
        assert!(body.references_global(rec), "{name}: {body}");
        assert!(!body.references_global(name));
    }
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "[4, 3, 2]");
}

#[test]
fn deep_proofs_stay_in_prop_and_erase_at_runtime() {
    let src = include_str!("../../../tests/proof-descent.nk");
    let v = verify(naktam_db::compile(src.into(), vec![]).unwrap()).unwrap();
    for (name, rec) in [("lengthProof", "inductD"), ("repeat", "inductNat")] {
        let body = &v.definitions()[name];
        assert!(body.references_global(rec), "{name}: {body}");
        assert!(!body.references_global(name));
    }
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "7");
}

#[test]
fn simultaneous_index_offsets_use_checked_proofs() {
    let src = include_str!("../../../tests/offsets.nk");
    let v = verify(naktam_db::compile(src.into(), vec![]).unwrap()).unwrap();
    for name in ["copyEq", "copyGrid"] {
        let body = &v.definitions()[name];
        assert!(body.references_global("recGrid"), "{name}: {body}");
        assert!(!body.references_global(name));
    }
    let back = &v.definitions()["back"];
    for lemma in [
        "recGrid",
        "#index.cancel",
        "#index.cancelOffset",
        "transport",
    ] {
        assert!(back.references_global(lemma), "{lemma}: {back}");
    }
    assert!(v.definitions()["origin"].references_global("#index.absurd"));
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "42");
}

#[test]
fn reduced_replay_uses_no_compatibility_judgments_for_lowered_programs() {
    use naktam_verify::verify_reduced;
    let check = |src: &str| verify_reduced(naktam_db::compile(src.into(), vec![]).unwrap());
    for src in [
        include_str!("../../../tests/descent.nk"),
        include_str!("../../../tests/dependent-descent.nk"),
        include_str!("../../../tests/offsets.nk"),
        include_str!("../../../tests/proof-descent.nk"),
        include_str!("../../../tests/branch-proofs.nk"),
        include_str!("../../../tests/indexed.nk"),
        include_str!("../../../tests/transport.nk"),
        include_str!("../../../tests/pairs.nk"),
        include_str!("../../../tests/schemas.nk"),
        include_str!("../../../tests/equality.nk"),
        include_str!("../../../tests/order.nk"),
        include_str!("../../../tests/tree.nk"),
    ] {
        check(src).unwrap();
    }
    let laws = r"sub : (x : Nat) -> x - x === 0
sub = x => Refl
one : (x : Nat) -> x * 1 === x
one = x => Refl
zero : (x : Nat) -> 0 === 0 * x
zero = x => Refl
minus : (x : Nat) -> x - 0 === x
minus = x => Refl
nested : (n : Nat) -> n + (n - n) === n
nested = n => Refl
positive : (n : Nat) -> NatSucc n > 0
positive = n => evidence
main = 1";
    let v = check(laws).unwrap();
    assert!(v.definitions()["nested"].references_global("#index.pullProof"));
    assert!(v.definitions()["positive"].references_global("#order.successorPositive"));
    for (name, proof) in [
        ("sub", "subtractSelf"),
        ("one", "zeroAdd"),
        ("zero", "zeroMultiply"),
        ("minus", "subtractZero"),
    ] {
        assert!(v.definitions()[name].references_global(&format!("#law.{proof}")));
    }
}

#[test]
fn type_families_and_dependent_arithmetic_use_checked_applications() {
    let src = include_str!("../../../tests/families.nk");
    let v = verify(naktam_db::compile(src.into(), vec![]).unwrap()).unwrap();
    for (name, rec) in [
        ("Family", "#family.Nat"),
        ("Shape", "#family.D"),
        ("Alternating", "#familyTable.Nat"),
    ] {
        assert!(v.definitions()[name].references_global(rec));
        assert!(!v.definitions()[name].references_global(name));
        assert!(!v.types.contains_key(rec));
    }
    for (name, op) in [("zeroAt", "#index.pull"), ("toZero", "transport")] {
        assert!(v.definitions()[name].references_global(op));
        assert!(v.definitions()[name].references_global("#law.subtractSelf"));
    }
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "[[7]]");
}

#[test]
fn long_manifest_derivations_use_checked_prefix_lemmas() {
    let src = format!(
        r#"p : Member "k" [{0}"k"]
p = evidence
all : Requires [{0}"k"] ["z", "k"]
all = evidence
pick : (p : Text -> Prop) -> All p [{0}"k"] -> p "k"
pick = p => h => evidence
main = 1"#,
        "\"z\", ".repeat(1024)
    );
    let v = verify(naktam_db::compile(src, vec![]).unwrap()).unwrap();
    for (name, lemma) in [
        ("p", "weakenBlocks"),
        ("all", "joinBlocks"),
        ("pick", "suffixBlocks"),
    ] {
        assert!(v.definitions()[name].references_global(&format!("#list.{lemma}")));
    }
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "1");
}

#[test]
fn matching_callbacks_lower_in_local_calls_signatures_and_proof_arguments() {
    let src = r"Flag : Type
Flag = Bool
apply : @{a : Type} -> @{b : Type} -> (a -> b) -> a -> b
apply = f => x => f x
choose : Nat -> ((Flag -> Nat) -> Flag -> Nat) -> Nat
choose = n => run => run (\{ True => n; False => 1; }) True
computed : apply (\{ True => 3; False => 9; }) True === 3
computed = Refl
use : ((n : Nat) -> n === n) -> 0 === 0
use = f => f 0
p : 0 === 0
p = use (\{ NatZero => Refl; NatSucc k => Refl; })
main = {
  x = apply (\{ Just a => a; Nothing => 0; }) (Just 8);
  [choose x apply, apply (\{ True => 9; False => x; }) False]
}";
    let v = verify(naktam_db::compile(src.into(), vec![]).unwrap()).unwrap();
    assert!(v.definitions()["p"].references_global("inductNat"));
    assert!(v.definitions()["choose"].references_global("recBool"));
    assert!(v.definitions()["main"].references_global("recMaybe"));
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "[8, 8]");
}

#[test]
fn manifest_expansion_exhaustion_is_not_a_proof() {
    let src = format!(
        "p : Member \"k\" [{}\"k\"]\np = evidence",
        "\"z\", ".repeat(8193)
    );
    reject(&src, "bounded proof term");
}

#[test]
fn two_step_type_recursion_cannot_use_the_immediate_child_result() {
    let src = r"Family : Nat -> Type
Family = \{ NatZero => Nat; NatSucc NatZero => Bool; NatSucc (NatSucc n) => Family n; }
x : Family 6
x = 8
main = x";
    assert_eq!(eval(src), "8");
    reject(&src.replace("Family 6", "Family 5"), "Bool");
}

#[test]
fn unit_laws_use_the_checked_match_and_both_directions_of_transport() {
    let src = r"one : (x : Nat) -> 1 * x === x
one = x => Refl
back : (x : Nat) -> x === 1 * x
back = x => Refl
across : (p : Nat -> Type) -> (n : Nat) -> p (1 * n) -> p (n - 0)
across = p => n => v => v
main = across (n => Nat) 3 17";
    let v = verify(naktam_db::compile(src.into(), vec![]).unwrap()).unwrap();
    for name in ["one", "back", "across"] {
        assert!(v.definitions()[name].references_global("#law.oneMultiply"));
    }
    let body = &v.definitions()["across"];
    for name in ["transport", "#index.pull", "#law.subtractZero"] {
        assert!(body.references_global(name), "{body}");
    }
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "17");
    reject(
        "bad : (n : Nat) -> 2 * n === n\nbad = n => Refl",
        "cannot establish evidence",
    );
}

#[test]
fn nested_manifest_premises_share_the_same_expansion_budget() {
    // Below the grouping depth cap; the sum of the individual proofs
    // and their lists, not any single prefix, exhausts the budget.
    let src = format!(
        "p : Requires [{}\"z\"] [\"z\"]\np = evidence",
        "\"z\", ".repeat(5000)
    );
    reject(&src, "bounded proof term");
}
