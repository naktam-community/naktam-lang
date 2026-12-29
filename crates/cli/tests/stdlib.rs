use naktam_verify::{Verified, verify};
use std::process::Command;

fn check(src: &str) -> anyhow::Result<Verified> {
    verify(naktam_db::compile(src.into(), vec![])?)
}
fn eval(src: &str) -> String {
    naktam_eval::evaluate(&check(src).unwrap()).unwrap()
}
fn reject(src: &str, message: &str) {
    let err = check(src).expect_err(src).to_string();
    assert!(err.contains(message), "{src}\n{err}");
}

#[test]
fn object_prelude_does_not_capture_existing_declarations() {
    assert_eq!(eval("output = x => x\nmain = output 1"), "1");
    assert_eq!(eval("Root ::= { Store : Root; }\nmain = Store"), "Store");
    check(include_str!("../../../Std/Path.nk")).unwrap();
}

#[test]
fn embedded_integer_and_rational_setoids_share_foundations() {
    assert_eq!(
        eval(include_str!("../../../tests/math-foundations.nk")),
        "[True, False, True, False, True, True, False]"
    );
    reject(
        r#"!{ Q = "Std/Rational.nk", Z = "Std/Integer.nk" }
zero : Q.Rat
zero = Q.Frac (Z.Diff 0 0) 0 Refl"#,
        "cannot establish evidence",
    );
}

#[test]
fn standard_modules_work_together_without_a_workspace() {
    assert_eq!(
        eval(include_str!("../../../tests/stdlib.nk")),
        r#"{ evens = [2, 4], first = 2, name = "demo", total = 6, valid = True, version = "1.0" }"#
    );
}

#[test]
fn open_imports_preserve_local_scope_and_reject_collisions() {
    let src = r#"!{ {...} = "Std/List.nk", {...} = "Std/Nat.nk" }
main = { xs = map succ [1, 2]; n = sum xs; sum = 3; n + sum }"#;
    assert_eq!(eval(src), "8");
    reject(
        r#"!{ {...} = "Std/List.nk", {...} = "Std/Maybe.nk" }"#,
        "conflicting unqualified import `map`",
    );
    reject(
        r#"!{ {...} = "Std/List.nk" } sum = 0"#,
        "conflicting unqualified import `sum`",
    );
}

#[test]
fn selective_imports_and_puns_bind_only_the_requested_names() {
    let src = include_str!("../../../tests/import-patterns.nk");
    assert_eq!(
        eval(src),
        "{ first = Just 4, singleton = { total = 9 }, total = 9, xs = [2, 3, 4] }"
    );
    for name in ["map", "fromMaybe", "reverse"] {
        reject(
            &format!("{src}\nbad = {name}"),
            &format!("Unknown identifier `{name}`"),
        );
    }
    reject(
        r#"!{ { missing = _, ... } = "Std/List.nk" }"#,
        "does not export `missing`",
    );
    reject(
        r#"!{ { sum = map, ... } = "Std/List.nk" }"#,
        "conflicting unqualified import `map`",
    );
    reject(
        r#"!{ { sum = f, map = f } = "Std/List.nk" }"#,
        "conflicting unqualified import `f`",
    );
    reject(
        r#"!{ _ = "Std/List.nk" }
main = sum [1]"#,
        "Unknown identifier `sum`",
    );
    assert_eq!(
        eval(
            r#"!{ _ = "Std/List.nk" }
sum = 1
main = {sum}"#
        ),
        "{ sum = 1 }"
    );
}

#[test]
fn record_puns_use_the_surrounding_scope_and_leave_blocks_alone() {
    let src = r"a = 1
b = 7
proof : {a} === { a = 1 }
proof = Refl
read = @{{ a } : { a : Nat }} => a
main = { a = 3; { a, renamed = b, grouped = (a), block = { b = a; b }, hidden = read @{{a}} } }";
    assert_eq!(
        eval(src),
        "{ a = 3, block = 3, grouped = 3, hidden = 3, renamed = 7 }"
    );
    assert_eq!(eval("a = 2\nmain = {a;}"), "2");
    reject("main = {missing}", "Unknown identifier `missing`");
}

#[test]
fn export_records_preserve_declaration_identity_and_check_inline_values() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("Api.nk"),
        r#"!{ V = "Std/Vec.nk" }
private = 20
valid : private === 20
valid = Refl
{
  Vector = V.Vec, Empty = V.Nil, Add = V.Cons, transform = V.map,
  Present = Just, Absent = Nothing,
  proof = valid, n = private, answer = private + 22, id = x => x,
}"#,
    )
    .unwrap();
    let run = |text: &str| {
        std::fs::write(dir.path().join("Main.nk"), text).unwrap();
        Command::new(env!("CARGO_BIN_EXE_naktam"))
            .current_dir(dir.path())
            .args(["eval", "Main.nk"])
            .output()
            .unwrap()
    };
    let result = run(r#"!{ A = "Api.nk" }
xs : A.Vector Nat 1
xs = A.transform (x => x + 1) (A.Add 2 A.Empty)
first : A.Vector Nat 1 -> Nat
first = \{ A.Add n _ => n; }
p : A.n === 20
p = A.proof
get : Maybe Nat -> Nat
get = \{ A.Present n => n; A.Absent => 0; }
main = { n = A.id (first xs + get (A.Present A.answer)), flag = A.id True }"#);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, b"{ flag = True, n = 45 }\n");
    // A punned re-export is the original declaration, not a wrapper
    // that specializes the function, constructor, type, or proof.
    std::fs::write(
        dir.path().join("Bridge.nk"),
        r#"!{ { Vector, Empty, Add = Push, transform, proof, n } = "Api.nk" }
{ Vector, Empty, Push, transform, proof, n }"#,
    )
    .unwrap();
    let result = run(r#"!{ { Vector = Vec, Push = Cons, ... } = "Bridge.nk" }
xs : Vec Nat 1
xs = transform (x => x + 1) (Cons 2 Empty)
first : Vec Nat 1 -> Nat
first = \{ Cons x _ => x; }
p : n === 20
p = proof
main = first xs + n"#);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, b"23\n");
    let result = run("!{ A = \"Api.nk\" }\nmain = A.private");
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("does not export `private`"));
    reject(
        "{ first = 1, second = first }",
        "Unknown identifier `first`",
    );
    reject("{ answer = 1 + True }", "Type mismatch");
    reject("{ answer = missing }", "Unknown identifier `missing`");
}

#[test]
fn maybe_is_the_only_optional_prelude_family() {
    assert_eq!(
        eval(
            r#"get : Maybe Nat -> Nat
get = foldMaybe 0 NatSucc
main = [get Nothing, get (Just 2)]"#
        ),
        "[0, 3]"
    );
    for (src, name) in [
        ("x : Option Nat\nx = Just 1", "Option"),
        ("main = Some 1", "Some"),
        ("main = None", "None"),
        ("main = pure @{Maybe} ?{optionMonad} 1", "optionMonad"),
    ] {
        reject(src, &format!("Unknown identifier `{name}`"));
    }
    reject(
        r#"!{ O = "Std/Option.nk" }
main = 1"#,
        "unknown standard module",
    );
}

#[test]
fn maybe_filters_and_either_projections_preserve_order() {
    let src = r#"!{ M = "Std/Maybe.nk", E = "Std/Either.nk" }
positive : Nat -> Maybe Nat
positive = \{ NatZero => Nothing; NatSucc n => Just (NatSucc n); }
xs : List (E.Either Text Nat)
xs = [E.Left "a", E.Right 3, E.Left "b", E.Right 5]
main = { filtered = M.mapMaybe positive [0,2,0,2,1], only = M.catMaybes [Nothing, Just 2, Just 1],
         missing = M.isNothing (E.toMaybe (E.fromMaybe "absent" (positive 0))),
         first = M.listToMaybe (E.rights xs), errors = E.lefts xs, swapped = E.swap (E.fromMaybe "absent" (Just 4)) }"#;
    assert_eq!(
        eval(src),
        r#"{ errors = ["a", "b"], filtered = [2, 2, 1], first = Just 3, missing = True, only = [2, 1], swapped = Std.Either.Left 4 }"#
    );
}

#[test]
fn maybe_and_either_laws_check_against_the_selected_implementations() {
    check(r#"!{ {...} = "Std/Maybe.nk", E = "Std/Either.nk", M = "Std/MaybeLaws.nk", EL = "Std/EitherLaws.nk",
  P = "Std/FunctionalLaws.nk", A = "Std/Applicative.nk", F = "Std/Functor.nk", D = "Std/Foldable.nk",
  T = "Std/Traversable.nk", I = "Std/Identity.nk", Laws = "Std/Laws.nk" }
m : P.MonadLaws Maybe
m = M.monad
f : P.FunctorLaws (E.Either Text)
f = EL.functor
a : P.ApplicativeLaws (E.Either Text)
a = EL.applicative
e : P.MonadLaws (E.Either Text)
e = EL.monad
t : Laws.TraverseIdentity (E.Either Text)
t = EL.traverseIdentity
fold : Laws.FoldMapList (E.Either Text)
fold = EL.foldMapList
fused : @{a : Type} -> @{b : Type} -> @{c : Type} -> (f : a -> Maybe b) -> (g : b -> Maybe c) -> (xs : List a)
     -> mapMaybe g (mapMaybe f xs) === mapMaybe (x => andThen g (f x)) xs
fused = M.mapMaybeFusion"#).unwrap();
    reject(
        r#"!{ {...} = "Std/Maybe.nk", L = "Std/MaybeLaws.nk", F = "Std/Functor.nk", P = "Std/FunctionalLaws.nk" }
drop : F.Functor Maybe
drop = a => b => { map = f => x => Nothing }
bad : P.FunctorLaws Maybe ?{drop}
bad = L.functor"#,
        "Type mismatch",
    );
}

#[test]
fn verified_numeric_structures_retain_their_laws_under_projection() {
    assert_eq!(
        eval(
            r#"!{ V = "Std/VerifiedNumeric.nk", N = "Std/Numeric.nk", D = "Std/Foldable.nk", B = "Std/Bool.nk" }
g = V.group (V.additiveGroup V.bits)
cancel : (x : Bool) -> (y : Bool) -> (z : Bool) -> (B.xor x y === B.xor x z) -> y === z
cancel = x => y => z => h => V.cancelLeft g x y z h
inv : @{a : Type} -> (v : V.VerifiedGroup a) -> (x : a) -> (fst v).inverse ((fst v).inverse x) === x
inv = V.inverseTwice
main = { n = D.fold @{Nat} ?{fst (V.multiplicative V.nat)} [2,3,4], b = N.minus @{Bool} ?{fst g} True True }"#
        ),
        "{ b = False, n = 24 }"
    );
    reject(
        r#"!{ V = "Std/VerifiedNumeric.nk", N = "Std/Numeric.nk", P = "Std/NumericLaws.nk" }
bad : N.Ring Bool
bad = { semiring = N.bits.semiring, negate = x => False }
forged = V.verifyRing bad P.bitRing"#,
        "Type mismatch",
    );
}

#[test]
fn permutations_preserve_membership_and_set_equality() {
    check(r#"!{ S = "Std/Set.nk", SL = "Std/SetLaws.nk", T = "Std/MergeSort.nk", P = "Std/Permutation.nk",
   R = "Std/Relation.nk", O = "Std/Sorted.nk", M = "Std/ListMembership.nk" }
equivalence : R.Equivalence ((s : S.Set Nat) => S.Same s)
equivalence = SL.equivalence
sortedSet : (xs : List Nat) -> S.Same (S.fromList xs) (S.fromList (T.sort xs))
sortedSet = xs => SL.fromListPermutation @{Nat} ?{S.natEq} xs (T.sort xs) (T.permutation R.natLe O.compareNat xs)
included : @{a : Type} -> (xs : List a) -> (ys : List a) -> P.Permutation xs ys -> M.Included xs ys
included = P.included"#).unwrap();
}

#[test]
fn folds_maybes_and_boolean_proofs_compute() {
    let src = r#"!{
  Nat = "Std/Nat.nk",
  Bool = "Std/Bool.nk",
  L = "Std/List.nk",
  M = "Std/Maybe.nk",
}
-- These inferred dependent types must retain their named matches for replay.
doubleNegation = (x : Bool) => Bool.notNot x
identity = (x : Maybe Nat) => M.mapIdentity x
numbers = L.concat [[1, 2], [], [3]]
order : L.foldLeft (acc => n => 10 * acc + n) 0 numbers === 123
order = Refl
p : L.reverse numbers === [3, 2, 1]
p = Refl
shortRight : L.zipWith (x => y => 10 * x + y) numbers [4, 5] === [14, 25]
shortRight = Refl
shortLeft : L.zipWith (x => y => 10 * x + y) [4] numbers === [41]
shortLeft = Refl
main = [L.sum (L.map Nat.factorial numbers), Nat.pow 2 5,
        M.fromMaybe 8 (L.head (L.filter Nat.isZero numbers)),
        M.fromMaybe 0 (M.map Nat.succ (L.head numbers))]"#;
    assert_eq!(eval(src), "[9, 32, 8, 2]");
    reject(
        &src.replace("=== 123", "=== 321"),
        "cannot establish evidence",
    );
    reject(
        "!{ List = \"Std/List.nk\" }\nmain = List.sum [True]",
        "expected Nat",
    );
}

#[test]
fn set_laws_and_membership_work_with_scoped_equality() {
    let src = r#"!{ S = "Std/Set.nk", M = "Std/ListMembership.nk", D = "Std/Decidable.nk" }
comm : @{a : Type} -> ?{d : D.DecEq a} -> (s : S.Set a) -> (t : S.Set a) -> S.Same (S.union s t) (S.union t s)
comm = s => t => S.unionCommutative @{a} ?{d} s t
keep : (x : Nat) -> (s : S.Set Nat) -> (t : S.Set Nat) -> S.Elem x s -> S.Elem x (S.union s t)
keep = x => s => t => h => S.elemUnion @{Nat} ?{S.natEq} x s t (S.Elem x (S.union @{Nat} ?{S.natEq} s t))
  (split => join => join (r => f => g => f h))
orig = S.fromList [Just 2,Nothing,Just 2]
more = S.insert (Just 1) orig
main = { old = S.contains (Just 1) orig, new = S.contains (Just 1) more, xs = S.toList more,
         absent = M.contains False [True,True] }"#;
    assert_eq!(
        eval(src),
        "{ absent = False, new = True, old = False, xs = [Just 1, Nothing, Just 2] }"
    );
    reject(
        r#"!{ S = "Std/Set.nk", M = "Std/ListMembership.nk", U = "Std/Subset.nk" }
bad : S.Set Nat
bad = U.make M.Unique [1,1] (p => k => k (h => h) (r => f => f (v => v) Refl))"#,
        "Type mismatch",
    );
}

#[test]
fn ordered_collections_share_certificates_and_reject_invalid_bounds() {
    assert_eq!(
        eval(include_str!("../../../examples/VerifiedCollections.nk")),
        r#"{ entries = [{ key = 1, value = "one" }, { key = 2, value = "new" }], found = Just "three", keys = [1, 2, 3], missing = Nothing }"#
    );
    reject(
        r#"!{ O = "Std/StrictOrder.nk" }
tie : O.Comparison 5 5
tie = O.Less Refl"#,
        "cannot establish evidence",
    );
    reject(
        r#"!{ T = "Std/BinarySearchTree.nk", B = "Std/BinaryTree.nk" }
t = B.Node (B.singleton { key = 7, value = True }) { key = 4, value = False } B.Empty
bad : T.Ordered t
bad = p => k => k (q => f => f Refl Refl Refl) Refl (r => g => g Refl Refl Refl Refl) Refl"#,
        "cannot establish evidence",
    );
}

#[test]
fn ordered_maps_replace_entries_and_search_both_sides() {
    let src = r#"!{ M = "Std/SortedMap.nk", T = "Std/BinarySearchTree.nk" }
mapHit : @{v : Type} -> (i : Nat) -> (x : v) -> (m : M.Map v) -> M.lookup i (M.insert i x m) === Just x
mapHit = M.lookupInsert
treeHit : @{v : Type} -> (i : Nat) -> (x : v) -> (t : T.BST v) -> T.lookup i (T.insert i x t) === Just x
treeHit = T.lookupInsert
sound : (i : Nat) -> (x : Nat) -> (t : T.BST Nat) -> (T.lookup i t === Just x) -> T.Has i x (fst t)
sound = i => x => t => T.lookupSound i x t
big = 1000000000000000000000000
m = M.insert 2 22 (M.insert big 3 (M.insert 1 1 (M.insert 2 2 M.empty)))
t = T.insert 1 11 (T.insert big 3 (T.insert 1 1 (T.insert 2 2 T.empty)))
main = { keys = M.keys (T.toList t), map = [M.lookup 2 m, M.lookup big m, M.lookup 0 m],
         tree = [T.lookup 1 t, T.lookup big t, T.lookup 3 t] }"#;
    assert_eq!(
        eval(src),
        "{ keys = [1, 2, 1000000000000000000000000], map = [Just 22, Just 3, Nothing], tree = [Just 11, Just 3, Nothing] }"
    );
}

#[test]
fn merge_sort_handles_carries_and_unpaired_runs() {
    let src = r#"!{ M = "Std/MergeSort.nk", B = "Std/Merge.nk", S = "Std/Sorted.nk",
  P = "Std/Permutation.nk", R = "Std/Relation.nk", L = "Std/List.nk" }
mergePerm : (xs : List Nat) -> (ys : List Nat) -> P.Permutation (L.append xs ys) (B.merge xs ys)
mergePerm = xs => ys => B.permutation R.natLe S.compareNat xs ys
mergeSorted : (xs : List Nat) -> (ys : List Nat) -> S.Sorted R.natLe xs -> S.Sorted R.natLe ys
           -> S.Sorted R.natLe (B.merge xs ys)
mergeSorted = xs => ys => B.ordered R.natLe S.compareNat xs ys
main = [M.sort [], M.sort [5], B.merge [0,2,4] [0,3,7,10], M.sort [8,7,6,5,4,3,2,1],
        fst (M.verified [13,7,0,9,9,1,7,4,0,11,8,2,6,6,5])]"#;
    assert_eq!(
        eval(src),
        "[[], [5], [0, 0, 2, 3, 4, 7, 10], [1, 2, 3, 4, 5, 6, 7, 8], [0, 0, 1, 2, 4, 5, 6, 6, 7, 7, 8, 9, 9, 11, 13]]"
    );
}

#[test]
fn length_measure_supports_induction_without_recursive_calls() {
    let src = r#"!{ W = "Std/WellFounded.nk", R = "Std/Relation.nk", L = "Std/List.nk" }
step : @{a : Type} -> (p : List a -> Prop) -> p []
    -> ((x : a) -> (xs : List a) -> p xs -> p (listCons x xs))
    -> (xs : List a) -> ((ys : List a) -> W.By L.length ys xs -> p ys) -> p xs
step = p => base => cons => \{
  ListNil => ih => base;
  ListCons x xs => ih => cons x xs (ih xs (R.leRefl (L.length xs)));
}
byLength : @{a : Type} -> (p : List a -> Prop) -> p []
        -> ((x : a) -> (xs : List a) -> p xs -> p (listCons x xs)) -> (xs : List a) -> p xs
byLength = p => base => cons => W.induction (W.By L.length) (W.measureWF L.length) p (step p base cons)"#;
    check(src).unwrap();
    reject(&src.replace("ih xs", "ih (listCons x xs)"), "Type mismatch");
}

#[test]
fn verified_sort_preserves_the_input_and_orders_every_pair() {
    let src = r#"!{ T = "Std/Sort.nk", S = "Std/Sorted.nk", R = "Std/Relation.nk",
   P = "Std/Permutation.nk", L = "Std/List.nk" }
sorted : (xs : List Nat) -> S.Pairwise R.natLe (fst (T.verified xs))
sorted = xs => S.pairwise R.natLe R.leTrans (fst (T.verified xs)) (T.resultSorted R.natLe xs (T.verified xs))
size : (xs : List Nat) -> L.length xs === L.length (fst (T.verified xs))
size = xs => P.length xs (fst (T.verified xs)) (T.resultPermutation R.natLe xs (T.verified xs))
main = [T.sort [], T.sort [2,1,1,2], fst (T.verified [4,3,2,1]), T.sort [0,1,2]]"#;
    for module in ["Std/Sort.nk", "Std/MergeSort.nk"] {
        assert_eq!(
            eval(&src.replace("Std/Sort.nk", module)),
            "[[], [1, 1, 2, 2], [1, 2, 3, 4], [0, 1, 2]]"
        );
        let jobs = include_str!("../../../examples/VerifiedSort.nk").replace("Std/Sort.nk", module);
        assert_eq!(
            eval(&jobs),
            r#"[{ name = "fetch", priority = 1 }, { name = "build", priority = 2 }, { name = "test", priority = 2 }]"#
        );
    }
}

#[test]
fn certificates_cannot_drop_duplicates_or_justify_a_wrong_comparison() {
    reject(
        r#"!{ P = "Std/Permutation.nk" }
lose : P.Permutation [1,1] [1]
lose = P.refl [1]"#,
        "Type mismatch",
    );
    reject(
        r#"!{ S = "Std/Sorted.nk", R = "Std/Relation.nk" }
bad : S.Compare R.natLe
bad = x => y => S.Before Refl"#,
        "cannot establish evidence",
    );
    reject(
        r#"!{ S = "Std/Sorted.nk", R = "Std/Relation.nk" }
wrong : S.Sorted R.natLe [2,1]
wrong = S.cons R.natLe 2 [1] Refl (S.cons R.natLe 1 [] Refl Refl)"#,
        "cannot establish evidence",
    );
}

#[test]
fn sorting_and_decisions_keep_large_numerals_compact() {
    let src = r#"!{ T = "Std/Sort.nk", D = "Std/Decidable.nk" }
big = 1000000000000000000000000
main = { same = D.isYes (D.decide big big), different = D.isYes (D.decide 1 big),
         ordered = fst (T.verified [big + 1, big, 0]) }"#;
    assert_eq!(
        eval(src),
        "{ different = False, ordered = [0, 1000000000000000000000000, 1000000000000000000000001], same = True }"
    );
}

#[test]
fn subset_checks_and_maps_require_the_correct_predicate() {
    let src = r#"!{ S = "Std/Subset.nk", D = "Std/Decidable.nk" }
Zero : Nat -> Prop
Zero = x => x === 0
checked : Nat -> Maybe (S.Subset Nat Zero)
checked = S.check Zero D.zero
next : S.Subset Nat Zero -> S.Subset Nat (x => x === 1)
next = S.map Zero (x => x === 1) NatSucc (x => eq => cong NatSucc eq)
get = x => (\{ Just z => Just (fst (next z)); Nothing => Nothing; }) (checked x)
main = [get 0, get 1]"#;
    assert_eq!(eval(src), "[Just 1, Nothing]");
    reject(&src.replace("cong NatSucc eq", "eq"), "Type mismatch");
}

#[test]
fn list_laws_apply_to_arbitrary_elements_and_folds() {
    check(r#"!{ L = "Std/List.nk", P = "Std/ListLaws.nk" }
reverse : @{a : Type} -> (xs : List a) -> L.reverse (L.reverse xs) === xs
reverse = P.reverseReverse
size : @{a : Type} -> (xs : List a) -> (ys : List a) -> L.length (L.append xs ys) === L.length xs + L.length ys
size = P.lengthAppend
filter : @{a : Type} -> (p : a -> Bool) -> (xs : List a) -> (ys : List a)
      -> L.filter p (L.append xs ys) === L.append (L.filter p xs) (L.filter p ys)
filter = P.filterAppend
fold : @{a : Type} -> @{b : Type} -> (s : a -> b -> b) -> (z : b) -> (xs : List a) -> (ys : List a)
    -> foldList s z (L.append xs ys) === foldList s (foldList s z ys) xs
fold = P.foldAppend"#).unwrap();
}

#[test]
fn tree_effects_follow_inorder_and_preserve_shape() {
    let src = r#"!{ B = "Std/BinaryTree.nk", F = "Std/Functor.nk", D = "Std/Foldable.nk",
    T = "Std/Traversable.nk", S = "Std/State.nk" }
tree = B.Node (B.singleton 1) 2 (B.Node B.Empty 3 (B.singleton 4))
number : Nat -> S.State Nat Nat
number = x => { i <- S.modify NatSucc; pure (i * 10 + x) }
restore : @{a : Type} -> (xs : B.Tree a) -> B.mirror (B.mirror xs) === xs
restore = B.mirrorTwice
main = { r = S.run (T.traverse number tree) 5;
  { mirror = B.toList (B.mirror tree), mapped = D.toList (F.map NatSucc tree),
    numbered = B.toList r.value, final = r.state } }"#;
    assert_eq!(
        eval(src),
        "{ final = 9, mapped = [2, 3, 4, 5], mirror = [4, 3, 2, 1], numbered = [51, 62, 73, 84] }"
    );
}

#[test]
fn immutable_map_updates_shadow_and_delete_without_changing_old_versions() {
    let src = r#"!{ M = "Std/Map.nk", F = "Std/Functor.nk", D = "Std/Decidable.nk" }
old = M.insert 1 11 M.empty
more = M.insert 2 22 (M.insert 1 111 old)
new = M.remove 1 more
unchanged : @{k : Type} -> ?{d : D.DecEq k} -> (i : k) -> (j : k) -> (m : M.Map k Nat)
         -> D.Not (i === j) -> M.lookup i (M.remove j m) === M.lookup i m
unchanged = i => j => m => no => M.lookupRemoveOther @{k} ?{d} i j m no
main = [M.lookup 1 old, M.lookup 1 more, M.lookup 1 new, M.lookup 2 new, M.lookup 2 (F.map NatSucc new)]"#;
    assert_eq!(eval(src), "[Just 11, Just 111, Nothing, Just 22, Just 23]");
}

#[test]
fn logic_and_relations_compose_over_open_propositions() {
    check(
        r#"!{ L = "Std/Logic.nk", R = "Std/Relation.nk" }
flip : @{p : Prop} -> @{q : Prop} -> L.Or p q -> L.Or q p
flip = h => L.cases h (x => L.right x) (y => L.left y)
comm : @{p : Prop} -> @{q : Prop} -> L.Iff (L.And p q) (L.And q p)
comm = L.iff (h => L.both (L.second h) (L.first h)) (h => L.both (L.second h) (L.first h))
byValue : (f : Nat -> Nat) -> R.Equivalence (R.on f)
byValue = f => R.onEquivalence f
antisym : (x : Nat) -> (y : Nat) -> R.natLe x y -> R.natLe y x -> x === y
antisym = R.antisymmetric R.natLe R.natPartialOrder
chain : (x : Nat) -> (y : Nat) -> (z : Nat) -> R.natLe x y -> R.natLe y z -> x <= z
chain = x => y => z => xy => yz => R.toLe x z (R.leTrans x y z xy yz)"#,
    )
    .unwrap();
    reject(
        r#"!{ L = "Std/Logic.nk" }
bad : @{p : Prop} -> @{q : Prop} -> L.And p q -> q
bad = h => L.first h"#,
        "Type mismatch",
    );
}

#[test]
fn finite_round_trips_supply_bounded_equality_and_vector_proofs() {
    assert_eq!(eval(include_str!("../../../examples/Proofs.nk")), "[5, 11]");
    let src = r#"!{ F = "Std/Fin.nk", P = "Std/FinLaws.nk", D = "Std/Decidable.nk" }
bound : @{n : Nat} -> (i : F.Fin n) -> F.toNat i + 1 <= n
bound = i => P.bounded i
roundTrip : @{n : Nat} -> (i : F.Fin n) -> F.fromNat n (F.toNat i) === Just i
roundTrip = i => P.roundTrip i
x : F.Fin 3
x = F.FS F.FZ
main = [D.isYes (D.decide x F.FZ), D.isYes (D.decide x x)]"#;
    assert_eq!(eval(src), "[False, True]");
    reject(
        r#"!{ R = "Std/Reasoning.nk" }
bad : 2 === 3
bad = R.step 2 Refl (R.end 3)"#,
        "Type mismatch",
    );
}

#[test]
fn law_packages_do_not_certify_an_unrelated_implementation() {
    check(
        r#"!{ P = "Std/FunctionalLaws.nk", F = "Std/Functor.nk", A = "Std/Applicative.nk" }
list : P.FunctorLaws List
list = P.listFunctor
maybe : P.ApplicativeLaws Maybe
maybe = P.maybeApplicative"#,
    )
    .unwrap();
    reject(
        r#"!{ P = "Std/FunctionalLaws.nk" }
drop : Monad Maybe
drop = a => b => { pure = Just, bind = x => k => Nothing }
bad : P.MonadLaws Maybe
bad = P.maybeMonadLaws"#,
        "Type mismatch",
    );
}

#[test]
fn traversal_laws_track_the_effect_pair_and_preserving_transformation() {
    let src = r#"!{ X = "Std/TraversalLaws.nk", T = "Std/Traversable.nk", I = "Std/Identity.nk",
    A = "Std/Applicative.nk", C = "Std/Compose.nk" }
proof : X.TraversalLaws Maybe I.Identity List
proof = X.maybeTraversal @{List} ?{A.listApplicative}
wrap : (a : Type) -> I.Identity a -> Maybe a
wrap = a => x => Just (I.run x)
unit : X.PreservesPure wrap
unit = a => x => Refl
mapping : X.PreservesMap wrap
mapping = a => b => k => xs => Refl
law : @{a : Type} -> @{b : Type} -> (f : a -> I.Identity b) -> (xs : Maybe a)
   -> wrap (Maybe b) (T.traverse f xs) === T.traverse (x => wrap b (f x)) xs
law = f => xs => X.maybeNaturality @{I.Identity} @{Maybe}
  ?{A.fromMonad @{I.Identity} ?{I.identityMonad}} ?{A.fromMonad @{Maybe} ?{maybeMonad}}
  wrap unit mapping f xs
main = C.run (T.traverse (x => C.Wrap (Just [x,x+1])) [1,3])"#;
    assert_eq!(eval(src), "Just [[1, 3], [1, 4], [2, 3], [2, 4]]");
}

#[test]
fn verified_operations_are_tied_to_their_laws() {
    let src = r#"!{ V = "Std/Verified.nk", D = "Std/Foldable.nk",
    R = "Std/Numeric.nk", P = "Std/NumericLaws.nk" }
insertUnit : @{a : Type} -> (v : V.VerifiedMonoid a) -> (x : a) -> (y : a)
          -> (fst v).combine ((fst v).combine x (fst v).empty) y === (fst v).combine x y
insertUnit = v => x => y => cong (z => (fst v).combine z y) (V.right v x)
natural : P.SemiringLaws R.nat
natural = P.natSemiring
bits : P.RingLaws R.bits
bits = P.bitRing
main = { folded = D.fold @{Nat} ?{fst V.product} [2,3,4], poly = R.polynomial [2,3,4] 2,
         bit = R.minus True True, unit = R.power 0 0 }"#;
    assert_eq!(
        eval(src),
        "{ bit = False, folded = 24, poly = 24, unit = 1 }"
    );
    reject(
        r#"!{ V = "Std/Verified.nk", A = "Std/Algebra.nk", N = "Std/NatLaws.nk" }
bad = V.verifyMonoid A.product N.sumLeft N.productRight N.productAssociative"#,
        "expected (x : Nat) -> 1 * x = x",
    );
    reject(
        "!{ R = \"Std/Numeric.nk\" }\nmain = R.minus 1 2",
        "no implementation of Std.Numeric.Group Nat",
    );
}

#[test]
fn decisions_and_finite_positions_supply_checked_vector_inputs() {
    assert_eq!(
        eval(include_str!("../../../examples/CheckedIndex.nk")),
        "{ invalid = Nothing, other = Nothing, same = Just [4, 8], valid = Just 8 }"
    );
    let src = r#"!{ V = "Std/Vec.nk", F = "Std/Fin.nk" }
xs = V.Cons 1 (V.singleton 2)
ys = V.replace (F.FS F.FZ) 5 xs
readBack : V.index (F.FS F.FZ) ys === 5
readBack = V.indexReplace (F.FS F.FZ) 5 xs
main = V.toList (V.append (V.zipWith (x => y => x + y) xs ys) (V.singleton (V.index F.FZ ys)))"#;
    assert_eq!(eval(src), "[2, 7, 1]");
    reject(
        r#"!{ F = "Std/Fin.nk", V = "Std/Vec.nk" }
main = V.index (F.FS F.FZ) (V.singleton 1)"#,
        "Type mismatch",
    );
    reject(
        "!{ D = \"Std/Decidable.nk\" }\nbad : D.Dec (2 === 3)\nbad = D.Yes Refl",
        "cannot establish evidence",
    );
}

#[test]
fn ordering_and_decidable_equality_are_distinct() {
    let src = r#"!{ O = "Std/Order.nk", D = "Std/Decidable.nk" }
main = [O.same [Just 1, Nothing] [Just 1, Nothing], O.same "left" "right",
        O.same (O.min [1,2] [1,3]) [1,2], O.same (O.max [1] [1,2]) [1,2],
        D.isYes (D.decide (Just True) (Just False)), D.isYes (D.decide (Just 7) (Just 7))]"#;
    assert_eq!(eval(src), "[True, False, True, True, False, True]");
}

#[test]
fn alternatives_bimaps_and_new_traversable_containers() {
    let src = r#"!{ B = "Std/Bifunctor.nk", E = "Std/Either.nk", F = "Std/Functor.nk",
    D = "Std/Foldable.nk", T = "Std/Traversable.nk", A = "Std/Alternative.nk", N = "Std/NonEmpty.nk" }
x : E.Either Nat Nat
x = E.Right 2
y : E.Either Nat Nat
y = E.Left 7
same = n => n
main = {
  left = E.either same same (B.first E.Either NatSucc y),
  right = E.toMaybe (B.second E.Either NatSucc x),
  fail = E.toMaybe (T.sequence [x,y]),
  ok = F.map N.toList (T.traverse (z => Just (z + 1)) (N.More 2 [3,4])),
  size = D.length y, fallback = A.choice [Nothing, Just 2, Just 3], all = A.optional [2,3],
}"#;
    assert_eq!(
        eval(src),
        "{ all = [Just 2, Just 3, Nothing], fail = Nothing, fallback = Just 2, left = 8, ok = Just [3, 4, 5], right = Just 3, size = 0 }"
    );
}

#[test]
fn reader_scope_writer_order_and_state_threading() {
    assert_eq!(
        eval(include_str!("../../../examples/monads/Effects.nk")),
        r#"{ numbered = { state = 9, value = [{ index = 7, name = "first" }, { index = 8, name = "second" }] }, reader = 9, writer = { log = [2, 3], value = 5 } }"#
    );
}

#[test]
fn vectors_keep_their_indices_across_aliases_patterns_and_folds() {
    let src = r#"!{ V = "Std/Vec.nk", W = "Std/Vec.nk", Nat = "Std/Nat.nk" }
first : W.Vec Nat 2 -> Nat
first = \{ V.Cons x _ => x; }
xs = W.Cons 4 (V.singleton 9)
ys : V.Vec Nat 2
ys = V.map Nat.succ xs
main = [first ys, V.head (W.tail ys), W.foldVec 0 (x => n => x + n) ys]"#;
    let v = check(src).unwrap();
    assert!(v.definitions()["first"].references_global("#index.absurd"));
    for suffix in [".head", ".tail"] {
        let (name, body) = v
            .definitions()
            .iter()
            .find(|(n, _)| n.ends_with(suffix))
            .unwrap();
        assert!(body.references_global("#index.absurd"), "{name}: {body}");
        if suffix == ".tail" {
            assert!(body.references_global("transport"));
        }
    }
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "[5, 10, 15]");
    reject(
        &src.replace("ys : V.Vec Nat 2", "ys : V.Vec Nat 3"),
        "Type mismatch",
    );
    reject(
        "!{ V = \"Std/Vec.nk\" }\nxs : V.Vec Nat 0\nxs = V.Nil\nmain = V.head xs",
        "Type mismatch",
    );
}

#[test]
fn gadt_rows_preserve_typed_paths_and_reject_duplicate_labels() {
    assert_eq!(
        eval(include_str!("../../../examples/RecordGadt.nk")),
        r#"["demo", "demo", "1.0"]"#
    );
    let src = r#"!{ R = "Std/RecordGadt.nk" }
base = R.insert "n" 21 R.empty
row = R.insert "twice" ((x : Nat) => x + x) base
same : R.get "n" row === R.get "n" base
same = R.getOld "twice" ((x : Nat) => x + x) "n" R.Here base
first : R.get "n" base === 21
first = R.getNew "n" 21 R.empty
"#;
    assert_eq!(
        eval(&format!(r#"{src}main = R.get "twice" row (R.get "n" row)"#)),
        "42"
    );
    for (expr, message) in [
        (r#"R.insert "n" True row"#, "cannot establish evidence"),
        (r#"R.get "missing" base"#, "no implementation"),
        (r#"R.get "n" ?{R.Here} row"#, "Type mismatch"),
        (r#"R.get "n" R.empty"#, "no implementation"),
        ("R.Wrap 0", "does not export `Wrap`"),
    ] {
        reject(&format!("{src}main = {expr}"), message);
    }
    reject(
        &format!(
            r#"{src}main : Bool
main = R.get "n" base"#
        ),
        "no implementation",
    );
    let paths = r#"main = [R.get "n" ?{R.There R.Here} row,
        R.getAt "n" (R.There R.Here) row, R.get "n" ?{evidence} row,
        R.get "n" (R.get "inner" (R.insert "inner" row R.empty))]"#;
    assert_eq!(eval(&format!("{src}{paths}")), "[21, 21, 21, 21]");
}

#[test]
fn gadt_layout_is_independent_of_insertion_order() {
    assert_eq!(
        eval(include_str!("../../../examples/RecordLayout.nk")),
        r#"["demo", "demo"]"#
    );
    let src = r#"!{ R = "Std/RecordGadt.nk" }
layout = ["count", "name", "valid"]
x = R.finish @{layout} (R.add "count" 42 (R.add "name" "demo" (R.add "valid" True R.start)))
y = R.finish @{layout} (R.add "valid" True (R.add "name" "demo" (R.add "count" 42 R.start)))
same : x === y
same = Refl
rows = [x, y]
main = { name = R.get "name" x, valid = R.get "valid" y, count = R.get "count" y }"#;
    assert_eq!(eval(src), r#"{ count = 42, name = "demo", valid = True }"#);
    reject(&src.replace("42 R.start", "True R.start"), "Type mismatch");
    check(
        r#"!{ R = "Std/RecordGadt.nk" }
unit : R.finish @{[]} R.start === R.empty
unit = Refl
main = 0"#,
    )
    .unwrap();
}

#[test]
fn gadt_builder_tracks_membership_and_preserves_abstract_fields() {
    let src = r#"!{ R = "Std/RecordGadt.nk" }
withCount : @{ks : List Text} -> @{f : Text -> Type} -> ?{R.Fresh "count" ks}
         -> R.Builder ks f -> R.Builder (listCons "count" ks) (R.Extend "count" Nat f)
withCount = b => R.add "count" 42 b

keepName : @{ks : List Text} -> @{f : Text -> Type} -> ?{R.Fresh "count" ks}
        -> ?{R.At "name" ks} -> (b : R.Builder ks f)
        -> R.lookup "name" (withCount b) === R.lookup "name" b
keepName = b => R.addOld "count" 42 "name" b

base = R.add "name" "demo" R.start
b = withCount base
first : R.lookup "count" b === 42
first = R.addNew "count" 42 base
old : R.lookup "name" b === "demo"
old = keepName base
layout = ["name", "count"]
kept : R.get "count" (R.finish @{layout} b) === R.lookup "count" b
kept = R.finishAt layout "count" (R.Next R.First) b
"#;
    assert_eq!(
        eval(&format!(r#"{src}main = R.lookup "name" b"#)),
        r#""demo""#
    );
    for (expr, message) in [
        ("R.finish b", "ambiguous implicit argument"),
        (r#"R.add "name" True b"#, "cannot establish evidence"),
        (
            r#"R.finish @{["name", "count", "name"]} b"#,
            "cannot establish evidence",
        ),
        (r#"R.finish @{["count"]} b"#, "cannot establish evidence"),
        (
            r#"R.finish @{["name", "count", "missing"]} b"#,
            "cannot establish evidence",
        ),
        (r#"R.lookup "missing" b"#, "no implementation"),
        (r#"R.BuildRow (k => 1)"#, "does not export `BuildRow`"),
    ] {
        reject(&format!("{src}main = {expr}"), message);
    }
    // Compact list literals must expose both candidate positions, not
    // silently choose the first occurrence when labels repeat.
    reject(
        r#"!{ R = "Std/RecordGadt.nk" }
ambiguous : ?{R.At "n" ["n", "n"]} -> Nat
ambiguous = 5
main = ambiguous"#,
        "ambiguous implementation",
    );
}

#[test]
fn gadt_patterns_and_dot_selection_use_the_imported_reader() {
    let src = r#"!{ R = "Std/RecordGadt.nk" }
view = 0
name : @{row : Type} -> ?{R.Has "name" Text row} -> row -> Text
name = r => r.name
row = R.finish @{["count", "name"]} (R.add "name" "demo" (R.add "count" 42 R.start))
same : row.count === R.view "count" row
same = Refl
main = (\{ { name, count } => { n = count, text = name }; }) row"#;
    assert_eq!(eval(src), r#"{ n = 42, text = "demo" }"#);
    reject(
        &src.replace("{ name, count }", "{ name, count, absent }"),
        "no implementation",
    );
    reject(
        &src.replace("?{R.Has \"name\" Text row} -> ", ""),
        "no implementation",
    );
    let report = naktam_verify::analyze(&naktam_db::compile(src.into(), vec![]).unwrap());
    assert!(report.errors.is_empty());
    assert!(report.info.iter().any(|i| i.fields == ["count", "name"]));
}

#[test]
fn ordinary_records_use_checked_products_without_imports() {
    let src = r#"Row : Type
Row = { z : Bool, a : Nat }
base : Row
base = insert "z" True { a = 42 }
other = merge { z = True } { a = 42 }
same : base === other
same = Refl
read : Row -> Nat
read = \{ { a } => a; }
main = read (override base { a = 7 })"#;
    let program = check(src).unwrap();
    assert_eq!(naktam_eval::evaluate(&program).unwrap(), "7");
    assert!(program.definitions()["Row"].references_global("#product.Row"));
    assert!(program.definitions()["base"].references_global("#product.Wrap"));
    assert!(program.definitions()["other"].references_global("#product.disjoint"));
    assert!(program.definitions()["read"].references_global("#product.first"));
    assert!(!program.host_layouts().contains_key("#product.Wrap"));
}

#[test]
fn gadt_paths_cross_proofs_and_both_halves_of_wide_literals() {
    let src = r#"!{ R = "Std/Record.nk" }
ok : 1 === 1
ok = Refl
row = { a = ok, b = 2, c = 3, d = 4, e = 5, f = 6, g = 7, h = 8, i = 9 }
changed = R.put "i" 42 (R.put "b" 10 row)
still : 1 === 1
still = changed.a
main = [R.get "b" changed, changed.i, R.view "i" row]"#;
    assert_eq!(eval(src), "[10, 42, 9]");
}

#[test]
fn override_preserves_an_explicit_noncanonical_layout() {
    let src = r#"!{ R = "Std/RecordGadt.nk" }
row = R.insert "z" True (R.insert "a" 1 R.empty)
same : override row { a = 2 } === R.put "a" 2 row
same = Refl
main = (override row { a = 2 }).a"#;
    assert_eq!(eval(src), "2");
}

#[test]
fn imported_record_literals_are_canonical_gadt_rows() {
    let src = r#"!{ R = "Std/RecordGadt.nk", L = "Std/List.nk" }
First : Type
First = { z : Bool, a : Nat }
Second : Type
Second = { a : Nat, z : Bool }
left : First
left = { z = True, a = 42 }
right : Second
right = { a = 42, z = True }
same : First === Second
same = Refl
rows = [left, right]
main = L.map (R.get "a") rows"#;
    assert_eq!(eval(src), "[42, 42]");
    reject(&src.replace("z = True", "z = 1"), "Type mismatch");
}

#[test]
fn gadt_open_fields_preserve_the_input_type_and_obey_update_laws() {
    assert_eq!(
        eval(include_str!("../../../examples/OpenRecord.nk")),
        r#"["demo", "demo-1.0", "new-1.0"]"#
    );
    let src = r#"!{ R = "Std/RecordGadt.nk" }
name : @{row : Type} -> ?{R.Has "name" Text row} -> row -> Text
name = R.view "name"
rename : @{row : Type} -> ?{R.Has "name" Text row} -> Text -> row -> row
rename = R.put "name"

updated : @{row : Type} -> ?{R.Has "name" Text row} -> (v : Text) -> (xs : row) -> name (rename v xs) === v
updated = v => xs => R.viewPut "name" v xs
unchanged : @{row : Type} -> ?{R.Has "name" Text row} -> (xs : row) -> rename (name xs) xs === xs
unchanged = xs => R.putView "name" xs
lastWrite : @{row : Type} -> ?{R.Has "name" Text row} -> (x : Text) -> (y : Text) -> (xs : row)
         -> rename y (rename x xs) === rename y xs
lastWrite = x => y => xs => R.putPut "name" x y xs
fields = R.add "count" 42 (R.add "name" "old" R.start)
first = R.finish @{["name", "count"]} fields
last = R.finish @{["count", "name"]} fields
kept : R.view "count" (rename "new" last) === 42
kept = Refl
main = [name first, name (rename "new" first), name last, name (rename "new" last)]"#;
    assert_eq!(eval(src), r#"["old", "new", "old", "new"]"#);
    assert_eq!(
        eval(
            r#"!{ R = "Std/RecordGadt.nk" }
row = R.insert "f" ((x : Nat) => x + x) R.empty
main = R.view "f" row 21"#
        ),
        "42"
    );
}

#[test]
fn gadt_open_fields_require_an_existing_field_of_the_right_type() {
    let src = r#"!{ R = "Std/RecordGadt.nk" }
name : @{row : Type} -> ?{R.Has "name" Text row} -> row -> Text
name = R.view "name"
row = R.insert "name" 42 R.empty
"#;
    for expr in [
        "name R.empty",
        "name row",
        r#"R.put "name" True row"#,
        r#"R.put "extra" 5 row"#,
    ] {
        reject(&format!("{src}main = {expr}"), "no implementation");
    }
    reject(
        &format!("{src}main = R.Field R.Here"),
        "does not export `Field`",
    );
}

#[test]
fn mixed_input_products_support_signed_and_inferred_computations() {
    use naktam_db::lock::Object;
    let source = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", headers : Object.StoreRef = "headers", R = "Std/RecordGadt.nk" }
main : Build { tool : Object.ProducerRef, headers : Object.StoreRef }
forward : { tool : Object.ProducerRef, headers : Object.StoreRef } -> { tool : Object.ProducerRef, headers : Object.StoreRef }
forward = inputs => { tool = R.get "tool" inputs, headers = inputs.headers }
main = pure (forward { tool, headers })"#;
    let check = |text: &str| {
        let headers = Object::Output {
            drv: "symbolic".into(),
            name: "dev".into(),
        };
        let pins = [
            ("headers".into(), headers),
            ("tool".into(), Object::Drv("symbolic".into())),
        ]
        .into();
        verify(naktam_db::compile_with_inputs(text.into(), &pins)?)
    };
    let signature = source.lines().nth(1).unwrap();
    for text in [source.to_owned(), source.replace(signature, "")] {
        let v = check(&text).unwrap();
        let ("main", [arg]) = v.entry().unwrap().named() else {
            panic!()
        };
        assert_eq!(arg.named().0, "#product.Wrap");
        assert!(!v.definitions()["main"].references_global("Record"));
        let graph = naktam_eval::graph(&v).unwrap();
        assert!(graph.nodes.is_empty());
        assert_eq!(
            graph.outputs["tool"],
            naktam_eval::Ref::Input("tool".into())
        );
        assert_eq!(
            graph.outputs["headers"],
            naktam_eval::Export::Selected {
                drv: naktam_eval::Ref::Input("headers".into()),
                name: "dev".into(),
            }
        );
    }
    assert!(
        check(&source.replace("headers : Object.StoreRef", "headers : Object.ProducerRef"))
            .is_err()
    );
}

#[test]
fn object_ports_distinguish_absence_from_invalid_bindings() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", I = "Std/Interface.nk" }
port = I.stored "index" I.RawText
main = {
  item = ExportStore "index" (output tool "dev");
  other = ExportDrv "unused" tool;
  choice <- I.optional port (Exports [other, item]);
  (\{
    Nothing => pure (Exports []);
    Just x => pure (Exports [I.export port x]);
  }) choice
}"#;
    let graph = |entries: &str| {
        let text = src.replace("[other, item]", entries);
        let program = naktam_db::compile(text, vec!["tool".into()])?;
        naktam_eval::graph(&verify(program)?)
    };
    let result = graph("[other, item]").unwrap();
    assert!(result.nodes.is_empty());
    assert_eq!(
        result.outputs["index"],
        naktam_eval::Export::Selected {
            drv: naktam_eval::Ref::Input("tool".into()),
            name: "dev".into(),
        }
    );
    assert!(graph("[other]").unwrap().outputs.is_empty());
    for (entries, expected) in [
        ("[item, item]", "duplicate Store at index"),
        (r#"[ExportDrv "index" tool]"#, "expected Store at index"),
    ] {
        let err = graph(entries).unwrap_err().to_string();
        assert!(err.contains(expected), "{err}");
    }
}

#[test]
fn gadt_rows_keep_the_producer_and_named_output() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", R = "Std/RecordGadt.nk" }
main = {
  base = R.insert "source" tool R.empty;
  xs = R.insert "headers" (output tool "dev") base;
  fields = R.add "source" tool (R.add "headers" (output tool "dev") R.start);
  ordered = R.finish @{["headers", "name", "source"]} (R.add "name" "old" fields);
  changed = R.put "name" "new" ordered;
  selected = (\{ { source, headers } => { ref = source, path = headers }; }) changed;
  pure { first = R.get "headers" xs,
    second = output (R.get "source" xs) "dev",
    third = R.get "headers" ordered,
    fourth = output (R.get "source" ordered) "dev",
    fifth = selected.path,
    sixth = output selected.ref "dev" }
}"#;
    let program = naktam_db::compile(src.into(), vec!["tool".into()]).unwrap();
    let graph = naktam_eval::graph(&verify(program).unwrap()).unwrap();
    assert!(graph.nodes.is_empty());
    for key in ["second", "third", "fourth", "fifth", "sixth"] {
        assert_eq!(graph.outputs["first"], graph.outputs[key]);
    }
    assert_eq!(
        graph.outputs["first"],
        naktam_eval::Export::Selected {
            drv: naktam_eval::Ref::Input("tool".into()),
            name: "dev".into(),
        }
    );
}

#[test]
fn package_accepts_noncanonical_products_and_preserves_named_dependencies() {
    let src = r#"!{ B = "Std/Build.nk", R = "Std/RecordGadt.nk" }
producer = B.allocate evidence { name = "producer", system = "os", builder = "cmd", args = [], outputs = ["out", "dev"] }
headers : Text
headers = output producer "dev"
spec = { name = "consumer", system = "os", builder = "cmd", args = [headers] }
main = pure { result = B.allocate evidence (R.insert "env" { INCLUDE = headers } spec) }"#;
    let graph = naktam_eval::graph(&check(src).unwrap()).unwrap();
    assert_eq!(graph.nodes.len(), 2);
    let consumer = &graph.nodes[1];
    assert_eq!(consumer.name, "consumer");
    assert_eq!(consumer.args[0], consumer.env["INCLUDE"]);
    assert_eq!(
        consumer.args[0],
        [naktam_eval::Part::Named {
            drv: naktam_eval::Ref::Node(0),
            name: "dev".into()
        }]
    );
    reject(&src.replace("INCLUDE =", "out ="), "reserved environment");
}

#[test]
fn record_and_build_helpers_enforce_evidence_and_keep_dependencies() {
    reject(
        "!{ Record = \"Std/Record.nk\" }\nmain = Record.name { name = 1 }",
        "no implementation",
    );
    reject(
        r#"!{ Record = "Std/Record.nk" }
main = Record.withVersion "new" { version = "old" }"#,
        "cannot establish evidence",
    );
    let src = r#"!{ Object = "Std/Object.nk", bash : Object.ProducerRef = "bash", tool : Object.ProducerRef = "tool", B = "Std/Build.nk" }
main = {
  r = B.bash bash "x86_64-linux" "base" "echo hi";
  spec = B.appendArgs [tool.out] (B.rename "changed" r);
  pure { first = B.allocate evidence (B.withEnv { TOOL = tool.out } spec),
    second = B.runCommand bash "x86_64-linux" "second" "echo test" }
}"#;
    let compile = |s: &str| {
        verify(naktam_db::compile(
            s.into(),
            vec!["bash".into(), "tool".into()],
        )?)
    };
    let graph = naktam_eval::graph(&compile(src).unwrap()).unwrap();
    assert_eq!(graph.nodes.len(), 2);
    let first = &graph.nodes[0];
    assert_eq!(first.name, "changed");
    assert_eq!(first.args.len(), 3);
    assert!(
        matches!(&first.args[2][0], naktam_eval::Part::Output(naktam_eval::Ref::Input(k)) if k == "tool")
    );
    assert_eq!(first.args[2], first.env["TOOL"]);
    assert!(
        matches!(&graph.nodes[1].builder[1], naktam_eval::Part::Output(naktam_eval::Ref::Input(k)) if k == "bash")
    );
    assert!(
        compile(&src.replace("TOOL =", "out ="))
            .unwrap_err()
            .to_string()
            .contains("reserved environment")
    );
    reject(
        r#"!{ Build = "Std/Build.nk" }
main = Build.runCommand 1 "x86_64-linux" "test" "echo hi""#,
        "expected Drv",
    );
}

#[test]
fn cli_bundles_source_and_does_not_load_a_lookalike_module() {
    let dir = tempfile::tempdir().unwrap();
    let cmd = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_naktam"))
            .current_dir(dir.path())
            .args(args)
            .output()
            .unwrap()
    };
    let list = String::from_utf8(cmd(&["std"]).stdout).unwrap();
    for module in naktam_db::STANDARD_LIBRARY {
        assert!(list.lines().any(|line| line == module.name));
        assert_eq!(cmd(&["std", module.name]).stdout, module.source.as_bytes());
    }
    assert!(!cmd(&["std", "Std.Missing"]).status.success());
    std::fs::write(dir.path().join("Std.List.nk"), "invalid syntax!").unwrap();
    std::fs::write(
        dir.path().join("main.nk"),
        "!{ List = \"Std/List.nk\" }\nmain = List.sum [1, 2]",
    )
    .unwrap();
    let output = cmd(&["eval", "main.nk"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"3\n");
}

#[test]
fn path_roots_and_kinds_survive_command_and_edit_construction() {
    let imports = r#"!{ Object = "Std/Object.nk", P = "Std/Path.nk", C = "Std/Process.nk", F = "Std/File.nk", B = "Std/Build.nk" }
"#;
    let src = r#"main = {
  tool = P.bin P.output "my tool";
  cmd : C.Command P.Output = C.command tool ["a b", ""];
  C.argv (C.append cmd ["--end"])
}"#;
    assert_eq!(
        eval(&format!("{imports}{src}")),
        r#"["./bin/my tool", "a b", "", "--end"]"#
    );
    for expr in [
        r#"C.command (P.file P.work "notes") []"#,
        r#"P.dir (P.bin P.work "foo") "subdir""#,
        r#"F.Write (P.file P.output "notes") "text""#,
        r#"B.destination (P.file P.work "notes")"#,
        r#"F.Template (P.file P.work "template") (P.file P.output "out") []"#,
        r#"F.Replace P.work "a" "b""#,
        r#"F.MakeDir (P.file P.work "a")"#,
        r#"B.process "system" "name" (C.command (P.bin P.output "self") [])"#,
        r#"B.process "system" "name" (C.command (P.tool "cc") [])"#,
        r#"(d : Object.ProducerRef) => F.Write (P.file (P.store d) "input") "text""#,
    ] {
        reject(&format!("{imports}attempt = {expr}"), "Type mismatch");
    }
}

#[test]
fn actions_check_roots_and_file_kinds_before_compilation() {
    let program = r#"!{ A = "Std/Operation.nk", P = "Std/Path.nk", C = "Std/Process.nk", T = "Std/Task.nk" }
src = P.file P.work "src"
dest = P.file P.output "dest"
tool = P.bin P.work "tool"
main = EXPR"#;
    for expr in [
        "A.Install dest src",
        "A.Copy src dest",
        "A.Publish src dest",
        "A.Alias dest dest",
        "A.Symlink src dest",
        r#"A.Write src "text""#,
        r#"A.Directory P.output P.work "*""#,
        "A.run (C.command dest [])",
    ] {
        reject(&program.replace("EXPR", expr), "Type mismatch");
    }
    let plan = r#"T.serial [A.Publish tool (P.bin P.output "tool"),
        A.Execute (C.command tool ["", "join"]) [A.Set "FLAG" "a b"]]"#;
    check(&program.replace("EXPR", plan)).unwrap();
}

#[test]
fn direct_process_needs_no_shell_and_keeps_context_in_each_argument() {
    use naktam_eval::{Part, Ref};
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", data : Object.ProducerRef = "data", P = "Std/Path.nk", C = "Std/Process.nk", B = "Std/Build.nk" }
main = {
  generator = P.bin (P.store tool) "generator";
  file = P.file (P.store data) "input with spaces";
  cmd = C.command generator ["", "$(literal)", P.render file];
  pure { default = B.allocate evidence (B.process "x86_64-linux" "generated" cmd) }
}"#;
    let v = verify(naktam_db::compile(src.into(), vec!["tool".into(), "data".into()]).unwrap())
        .unwrap();
    let graph = naktam_eval::graph(&v).unwrap();
    let node = &graph.nodes[0];
    assert!(
        node.builder
            .contains(&Part::Output(Ref::Input("tool".into())))
    );
    assert_eq!(node.args.len(), 3);
    assert_eq!(node.args[0], [Part::Literal(String::new())]);
    assert_eq!(node.args[1], [Part::Literal("$(literal)".into())]);
    assert!(node.args[2].contains(&Part::Output(Ref::Input("data".into()))));
}

#[test]
fn c_dependencies_preserve_base_settings_and_check_all_contributions() {
    let src = r#"!{ C = "Std/C.nk", P = "Std/Path.nk", T = "Std/Platform.nk" }
host = T.Linux T.X86_64
dep : C.Dependency host
dep = { includes = [], definitions = [C.Define "FEATURE"], libraries = [C.math host] }
base = override C.cxxDefaults { flags = ["-Wall"] }
unchanged : (C.dependencies @{host} base []).options === base
unchanged = Refl
main = (C.dependencies base [dep]).options.flags"#;
    assert_eq!(eval(src), r#"["-Wall"]"#);
    for (field, invalid) in [
        ("C.math host", "C.math (T.Linux T.AArch64)"),
        ("includes = []", "includes = [P.work]"),
        (r#"C.Define "FEATURE""#, r#""-DFEATURE""#),
    ] {
        reject(&src.replace(field, invalid), "Type mismatch");
    }
}

#[test]
fn c_codegen_choices_are_exclusive_and_do_not_disable_wrapper_defaults() {
    let src = |body: &str| {
        format!(
            r#"!{{ C = "Std/C.nk", P = "Std/Path.nk" }}
main = {body}"#
        )
    };
    assert_eq!(
        eval(&src(
            r#"[C.codegenFlags C.O0 C.DriverStack, C.codegenFlags C.O1 C.StackStrong,
            C.codegenFlags C.O2 C.StackAll, C.codegenFlags C.O3 C.DriverStack,
            C.codegenFlags C.Os C.DriverStack, C.codegenFlags C.Og C.DriverStack]"#
        )),
        r#"[["-O0"], ["-O1", "-fstack-protector-strong"], ["-O2", "-fstack-protector-all"], ["-O3"], ["-Os"], ["-Og"]]"#,
    );
    for body in [
        "C.codegenFlags C.O2 C.O3",
        "C.codegenFlags C.StackAll C.DriverStack",
        r#"C.codegenFlags "-Os" C.StackStrong"#,
        "C.includeFlags [P.work]",
        "C.includeFlags [P.outputFile]",
    ] {
        reject(&src(body), "Type mismatch");
    }
}

#[test]
fn c_plans_preserve_target_object_order_and_argument_boundaries() {
    let program = r#"!{ Object = "Std/Object.nk", C = "Std/C.nk", T = "Std/Platform.nk", P = "Std/Path.nk",
    Cmd = "Std/Process.nk", L = "Std/List.nk" }
x86 = T.Linux T.X86_64
arm = T.Linux T.AArch64
cc = C.compiler x86 (P.tool "cc") (override C.defaults {
  standard = C.C17, definitions = [C.Define "FULL", C.DefineAs "MSG" "hello world"],
})
cross = C.compiler arm (P.tool "aarch64-linux-gnu-gcc") C.defaults
source = C.Unit P.work "main"
first = C.compile cc source
second = C.compile cc (C.Unit (P.dir P.work "src dir") "main")
out = P.executable P.work "app"
main = EXPR"#;
    let src = |expr: &str| program.replace("EXPR", expr);
    assert_eq!(
        eval(&src(
            "L.map Cmd.argv (C.commands (C.link cc out first [second] []))"
        )),
        concat!(
            r#"[["cc", "-std=c17", "-DFULL", "-DMSG=hello world", "-c", "-o", "./main.o", "./main.c"], "#,
            r#"["cc", "-std=c17", "-DFULL", "-DMSG=hello world", "-c", "-o", "./src dir/main.o", "./src dir/main.c"], "#,
            r#"["cc", "-o", "./app", "./main.o", "./src dir/main.o"]]"#,
        )
    );
    assert_eq!(eval(&src("T.system arm")), r#""aarch64-linux""#);
    for expr in [
        "C.link cc out first [C.compile cross source] []",
        "C.link cross out first [] []",
        r#"(d : Object.ProducerRef) => C.link cc out first [] [C.library arm (P.file (P.store d) "lib.a")]"#,
    ] {
        reject(&src(expr).replace("main =", "attempt ="), "AArch64");
    }
    for expr in [
        "C.link cc out [] [] []",
        "C.link cc out source [] []",
        "C.link cc out first [] [second]",
        r#"C.link cc (P.bin P.output "app") first [] []"#,
        r#"C.compile cc (C.Unit P.output "source")"#,
        r#"C.compiler arm (P.file P.work "not-a-driver") C.defaults"#,
    ] {
        reject(&src(expr), "Type mismatch");
    }
}

#[test]
fn library_plans_require_pic_for_shared_links_and_compile_dual_inputs_once() {
    let program = r#"!{ C = "Std/C.nk", T = "Std/Platform.nk", P = "Std/Path.nk",
  Lib = "Std/Library.nk", Cmd = "Std/Process.nk", L = "Std/List.nk" }
host = T.Linux T.X86_64
cc = C.compiler host (P.tool "cc") C.defaults
ar = Lib.archiver host (P.tool "ar")
foreign = Lib.archiver (T.Linux T.AArch64) (P.tool "cross-ar")
unit = C.Unit P.work "test"
ordinary = C.compile cc unit
pic = C.compilePIC cc unit
inputs = Lib.Inputs pic []
plain = Lib.Inputs ordinary []
names = Lib.layout "z" "1" "1.4"
main = EXPR"#;
    let src = |expr: &str| program.replace("EXPR", expr);
    let argv = |plan: &str| {
        eval(&src(&format!(
            "L.map Cmd.argv (Lib.commands names ({plan}))"
        )))
    };
    assert_eq!(
        argv("Lib.Archive ar plain"),
        r#"[["cc", "-std=c11", "-c", "-o", "./test.o", "./test.c"], ["ar", "rcs", "./libz.a", "./test.o"]]"#
    );
    let split = argv("Lib.Separate ar cc Lib.defaults plain inputs");
    assert_eq!(split.matches(r#""-c""#).count(), 2);
    assert!(split.contains(r#"["ar", "rcs", "./libz.a", "./test.o"]"#));
    assert!(split.contains(r#""./libz.so.1.4", "./.pic/test.o""#));
    reject(
        &src("Lib.useArchive Lib.Shared"),
        "cannot establish evidence",
    );
    reject(
        &src("Lib.useShared Lib.Static"),
        "cannot establish evidence",
    );
    let dual = argv("Lib.Dual ar cc Lib.defaults inputs");
    assert_eq!(dual.matches("\"-fPIC\"").count(), 1);
    assert!(dual.contains(r#"["ar", "rcs", "./libz.a", "./.pic/test.o"]"#));
    assert!(dual.contains(r#"["cc", "-shared", "-Xlinker", "-soname", "-Xlinker", "libz.so.1", "-o", "./libz.so.1.4", "./.pic/test.o"]"#));
    assert_eq!(
        argv("Lib.Dynamic cc Lib.defaults inputs"),
        dual.replace(r#"["ar", "rcs", "./libz.a", "./.pic/test.o"], "#, "")
    );
    for bad in [
        "Lib.Separate ar cc Lib.defaults plain plain",
        "Lib.Dual ar cc Lib.defaults plain",
        "Lib.Dynamic cc Lib.defaults plain",
        "Lib.Inputs pic [ordinary]",
    ] {
        reject(&src(bad), "Std.C.PIC");
    }
    reject(&src("Lib.Archive foreign inputs"), "AArch64");
    reject(
        &src("(objs : Lib.Stored host C.Ordinary) => Lib.sharedStored names cc Lib.defaults objs")
            .replace("main =", "attempt ="),
        "Std.C.PIC",
    );
    reject(
        &src("(objs : Lib.Stored host C.PIC) => Lib.archiveStored names foreign objs")
            .replace("main =", "attempt ="),
        "AArch64",
    );
    let with_math = argv("Lib.Dependent cc Lib.defaults inputs [C.math host]");
    assert!(with_math.ends_with(r#""./.pic/test.o", "-lm"]]"#));
    reject(
        &src("Lib.Dependent cc Lib.defaults inputs [C.math (T.Linux T.AArch64)]"),
        "AArch64",
    );
    reject(&src("Lib.Dependent cc Lib.defaults plain []"), "Std.C.PIC");
    reject(&src("Lib.Inputs [] []"), "Type mismatch");
    reject(
        &src("{ p : Lib.Plan host Lib.Both = Lib.Archive ar inputs; p }"),
        "Type mismatch",
    );
}

#[test]
fn list_prepend_preserves_shared_tails_and_fold_order() {
    let src = r#"!{ L = "Std/List.nk" }
main = {
  tail = [2, 3, 4];
  prepend = listCons 1;
  a = prepend tail;
  b = listCons 0 tail;
  c = L.append a b;
  { same = c == [1, 2, 3, 4, 0, 2, 3, 4], shorter = a == tail, tail = tail }
}"#;
    assert_eq!(
        eval(src),
        "{ same = True, shorter = False, tail = [2, 3, 4] }"
    );
}

#[test]
fn task_plans_preserve_barriers_and_serialize_duplicate_output_keys() {
    let program = r#"!{ T = "Std/Task.nk", L = "Std/List.nk", Cmd = "Std/Process.nk", P = "Std/Path.nk" }
plan = (tail : List Text) => L.concat [T.serial ["before"],
  T.parallelBy (x => x) "a" tail, T.serial ["after"]]
show = (xs : T.Plan Text) => T.interpret (x => [x])
  (first => rest => L.concat [["[", first], rest, ["]"]]) xs
main = EXPR"#;
    let src = |expr: &str| program.replace("EXPR", expr);
    assert_eq!(
        eval(&src(r#"show (T.map (x => "${x}!") (plan ["b", "c"]))"#)),
        r#"["before!", "[", "a!", "b!", "c!", "]", "after!"]"#
    );
    assert_eq!(
        eval(&src(r#"show (plan ["b", "a"])"#)),
        r#"["before", "a", "b", "a", "after"]"#
    );
    assert_eq!(
        eval(&src(r#"T.flatten (plan ["b"])"#)),
        r#"["before", "a", "b", "after"]"#
    );
    reject(
        &src(
            r#"{ p : T.Plan (Cmd.Command P.Search) = T.serial [Cmd.command (P.bin P.output "x") []]; p }"#,
        ),
        "Type mismatch",
    );
}

#[test]
fn toolchain_resolution_checks_roles_manifest_and_target() {
    let src = |expr: &str| {
        format!(
            r#"!{{ TC = "Std/Toolchain.nk", T = "Std/Platform.nk", C = "Std/C.nk", P = "Std/Path.nk" }}
x86 = T.Linux T.X86_64
kit = TC.kit x86 ["gcc", "mkdir", "ar"]
cc = TC.compiler kit TC.GCC C.defaults
main = {expr}"#
        )
    };
    assert_eq!(eval(&src("P.render (C.tool cc)")), r#""gcc""#);
    assert_eq!(eval(&src("TC.manifest kit")), r#"["gcc", "mkdir", "ar"]"#);
    for (expr, message) in [
        ("TC.compiler kit TC.Ar C.defaults", "Type mismatch"),
        ("TC.archiver kit TC.GCC", "Type mismatch"),
        ("TC.compiler kit TC.CC C.defaults", r#"Member "cc""#),
        (
            r#"TC.compiler (TC.kit x86 ["gcc"]) TC.GCC C.defaults"#,
            r#"Member "mkdir""#,
        ),
        ("TC.resolve kit TC.PatchElf", r#"Member "patchelf""#),
        (
            "{ arm : C.Compiler (T.Linux T.AArch64) = cc; arm }",
            "Type mismatch",
        ),
    ] {
        reject(&src(expr), message);
    }
}

#[test]
fn wrapper_flags_are_canonical_and_fortify_levels_are_exclusive() {
    let flags = |level: &str| {
        eval(&format!(
            r#"!{{ TC = "Std/Toolchain.nk" }}
main = TC.nixHardening (override TC.hardened {{ bindNow = False, fortify = TC.{level}, zeroCallUsedRegs = False }})"#
        ))
    };
    for (level, switches) in [
        ("Unfortified", ""),
        ("Fortify2", "fortify "),
        ("Fortify3", "fortify fortify3 "),
    ] {
        assert_eq!(
            flags(level),
            format!(
                r#""format {switches}libcxxhardeningfast pic relro stackclashprotection stackprotector strictflexarrays1 strictoverflow""#
            )
        );
    }
}

#[test]
fn archives_require_tar_and_only_the_selected_decoder() {
    let src = |tools: &str, format: &str, extra: &str| {
        format!(
            r#"!{{ Ar = "Std/Archive.nk", T = "Std/Platform.nk", TC = "Std/Toolchain.nk", P = "Std/Path.nk" }}
kit = TC.kit (T.Linux T.X86_64) [{tools}]
plan = (exe : P.Path P.Store P.Executable) => {{
  format : Ar.Tar (P.Path P.Store P.Executable) = {format};
  Ar.extract kit format (tool => tool) Ar.SingleRoot {extra}
}}
main = True"#
        )
    };
    let tools = r#""tar", "xz""#;
    check(&src(tools, "Ar.Xz", "")).unwrap();
    check(&src(r#""tar""#, "Ar.Lzip exe", "")).unwrap();
    reject(&src(tools, "Ar.Gzip", ""), r#"Requires ["gzip"]"#);
    reject(&src(r#""xz""#, "Ar.Xz", ""), r#"Member "tar""#);
    reject(
        &src(tools, "Ar.Xz", r#"(P.file P.work "src")"#),
        "Type mismatch",
    );
}

#[test]
fn workspace_reads_require_capabilities_and_publication() {
    let src = |expr: &str| {
        format!(
            r#"!{{ B = "Std/Build.nk", P = "Std/Path.nk", C = "Std/Process.nk",
    S = "Std/Scope.nk", T = "Std/Platform.nk", I = "Std/Permission.nk", F = "Std/File.nk" }}
file = P.file P.work "not-on-this-machine"
dest = P.file P.output "out"
r = override I.none {{ readWork = True }}
w = override I.none {{ writeOutput = True }}
env = B.environment (I.join r w) (T.Linux T.X86_64) ""
main = B.construct env "copy" (scope => {expr})"#
        )
    };
    check(&src(
        "bind (F.readLocal scope file) (F.outputBytes scope dest)",
    ))
    .unwrap();
    for expr in [
        r#"C.execute scope (C.command (P.tool "cc") []) []"#,
        "bind (F.readLocal scope file) (F.writeBytes scope file)",
    ] {
        reject(&src(expr), "cannot establish evidence");
    }
    reject(&src("workspaceBuild"), "workspaceBuild");
    reject(
        &src("F.directory scope P.output").replace("(I.join r w)", "r"),
        "cannot establish evidence",
    );
    reject(
        &src("F.readLocal scope file").replace("(I.join r w)", "w"),
        "cannot establish evidence",
    );
    reject(&src("F.readLocal scope P.work"), "Type mismatch");
    reject(&src("S.Active"), "Active");
}

#[test]
fn elf_installation_distinguishes_archives_dynamic_images_and_scripts() {
    let src = |expr: &str| {
        format!(
            r#"!{{ E = "Std/ELF.nk", P = "Std/Path.nk", TC = "Std/Toolchain.nk",
  T = "Std/Platform.nk", A = "Std/Operation.nk" }}
host = T.Linux T.X86_64
kit = TC.kit host ["patchelf", "strip"]
src = P.file P.work "lib"
dest = P.file P.output "lib"
ar = E.Static src dest
so = E.Library src dest
exe = E.Executable (P.executable P.work "tool") (P.bin P.output "tool")
main = {expr}"#
        )
    };
    for product in ["exe", "ar", "so"] {
        check(&src(&format!("E.install {product}"))).unwrap();
        check(&src(&format!("E.strip kit {product}"))).unwrap();
        if product != "ar" {
            check(&src(&format!("E.shrink kit {product}"))).unwrap();
        }
    }
    reject(&src("E.shrink kit ar"), "cannot establish evidence");
    reject(&src("E.strip (TC.kit host []) so"), r#"Member "strip""#);
    reject(
        &src("E.shrink (TC.kit host []) exe"),
        r#"Member "patchelf""#,
    );
    for expr in [
        "E.Static dest src",
        "E.Executable src dest",
        "E.wrapperRpath dest",
        "E.strip kit dest",
        "A.InstallScript src dest",
    ] {
        reject(&src(expr), "Type mismatch");
    }
}

#[test]
fn cxx_requires_a_matching_driver_standard_and_object_language() {
    let src = |expr: &str| {
        format!(
            r#"!{{ C = "Std/C.nk", TC = "Std/Toolchain.nk", T = "Std/Platform.nk",
  P = "Std/Path.nk", L = "Std/List.nk", Cmd = "Std/Process.nk" }}
host = T.Linux T.X86_64
kit = TC.kit host ["mkdir", "cc", "c++"]
cc = TC.compiler kit TC.CC C.defaults
cxx = TC.cxxCompiler kit TC.CXX C.cxxDefaults
unit = C.Unit P.work "example"
obj = C.compile cxx unit
out = P.executable P.work "app"
main = {expr}"#
        )
    };
    assert_eq!(
        eval(&src(
            "L.map Cmd.argv (C.commands (C.link cxx out obj [] []))"
        )),
        r#"[["c++", "-std=c++17", "-c", "-o", "./example.o", "./example.cc"], ["c++", "-o", "./app", "./example.o"]]"#
    );
    reject(
        &src(r#"TC.cxxCompiler (TC.kit host ["cc", "mkdir"]) TC.CXX C.cxxDefaults"#),
        r#"Member "c++""#,
    );
    for expr in [
        "TC.compiler kit TC.CXX C.defaults",
        "TC.cxxCompiler kit TC.CC C.cxxDefaults",
        "TC.cxxCompiler kit TC.CXX C.defaults",
        "override C.cxxDefaults { standard = C.GNU23 }",
        "C.link cc out obj [] []",
        "C.link cxx out obj [C.compile cc unit] []",
        "C.link cxx out (C.compilePIC cxx unit) [] []",
    ] {
        reject(&src(expr), "Type mismatch");
    }
}

#[test]
fn feature_probes_share_the_compilers_target_and_options() {
    let src = |feature: &str, expr: &str| {
        format!(
            r#"!{{ F = "Std/Config.nk", T = "Std/Platform.nk", C = "Std/C.nk",
 P = "Std/Path.nk", A = "Std/Operation.nk", Cmd = "Std/Process.nk", L = "Std/List.nk" }}
host = T.Linux T.X86_64
features : List (F.Requirement host)
features = [{{ feature = {feature}, define = C.Define "HAVE_FEATURE" }}]
cc = C.compiler host (P.tool "gcc") (override C.defaults {{ flags = ["-I./include directory"] }})
main = {expr}"#
        )
    };
    let args = r#"L.concat (L.map (\{ A.WriteWork _ text => [text]; A.Execute cmd _ => Cmd.argv cmd; _ => []; }) (F.checks cc features))"#;
    let rendered = eval(&src(r#"F.Function "math.h" "pow""#, args));
    assert!(rendered.contains("#include <math.h>") && rendered.contains("sizeof(&pow)"));
    assert!(rendered.contains(
        r#""gcc", "-std=c11", "-I./include directory", "-fsyntax-only", "./naktam-probe.c""#
    ));
    assert!(eval(&src("F.SSE2", args)).contains("__SSE2__"));
    reject(&src("F.Neon", args), "AArch64");
    reject(
        &src(
            "F.SSE2",
            "F.checks (C.compiler (T.Linux T.AArch64) (P.tool \"arm-cc\") C.defaults) features",
        ),
        "AArch64",
    );
}

#[test]
fn native_lowering_rejects_invalid_locations_and_argument_contexts() {
    let src = |expr: &str| {
        format!(
            r#"!{{ M = "Std/Machine.nk", F = "Std/LinuxFile.nk" }}
main = {expr}"#
        )
    };
    for expr in [
        "M.run (M.ret M.arg)",
        "M.compile [] [] [M.arg]",
        "F.readInto F.stdout M.arg M.arg",
    ] {
        reject(&src(expr), "Type mismatch");
    }
    for (expr, error) in [
        ("M.compile [] [] [M.run M.arg]", "argv layout mismatch"),
        (
            "M.compile [] [] [M.run (M.constant 18446744073709551616)]",
            "exceeds 64 bits",
        ),
        (
            r#"{ image = (M.compile [] [] []).image, args = ["extra"] }"#,
            "argument count mismatch",
        ),
        (
            r#"bind (M.publish "tool" { image = (M.compile [] [] []).image, args = ["extra"] })
                (r => pure (Exports [ExportStore "default" (refStore r)]))"#,
            "argument count mismatch",
        ),
    ] {
        let invalid = check(&src(expr)).unwrap();
        let failure = naktam_eval::executable(&invalid).unwrap_err();
        assert!(format!("{failure:#}").contains(error), "{failure:#}");
    }
    for expr in [
        "M.compile [] [tool.out] [M.run M.arg]",
        "M.compile [] [] [M.run (M.string tool.out)]",
        r#"bind (M.publish "tool" (M.compile [] [tool.out] [M.run M.arg]))
             (r => pure (Exports [ExportStore "default" (refStore r)]))"#,
    ] {
        let program = verify(
            naktam_db::compile(
                src(expr).replace(
                    "!{",
                    r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool","#,
                ),
                vec!["tool".into()],
            )
            .unwrap(),
        )
        .unwrap();
        let failure = naktam_eval::executable(&program).unwrap_err();
        assert!(
            format!("{failure:#}").contains("context-free text"),
            "{failure:#}"
        );
    }
}

#[test]
fn generated_headers_preserve_macro_values() {
    let src = r#"!{ C = "Std/C.nk", Config = "Std/Config.nk" }
main = Config.header [C.Define "ENABLED", C.DefineAs "EMPTY" "", C.DefineAs "SIZE" "(1 + 2)"]"#;
    assert_eq!(
        eval(src),
        r##""#define ENABLED 1\n#define EMPTY \n#define SIZE (1 + 2)\n""##
    );
}

#[test]
fn workspaces_require_permission_and_writable_paths() {
    let src = |body: &str| {
        format!(
            r#"!{{ P = "Std/Path.nk", F = "Std/File.nk", Cmd = "Std/Process.nk",
  Object = "Std/Object.nk", B = "Std/Build.nk", Perm = "Std/Permission.nk" }}
attempt = (d : Object.ProducerRef) => (w : B.Workspace Perm.build) => (none : B.Workspace Perm.none) => {body}"#
        )
    };
    for expr in [
        r#"F.writeText w (P.storeFile d) "bad""#,
        r#"F.outputText w (P.file P.work "file") "bad""#,
        r#"F.mkdir w (P.store d)"#,
        r#"F.importFile w (P.storeFile d) P.outputFile"#,
        r#"Cmd.command (P.storeFile d) []"#,
        r#"B.provided B.executable d.out"#,
    ] {
        reject(&src(expr), "Type mismatch");
    }
    for expr in [
        r#"F.writeText none (P.file P.work "file") "bad""#,
        r#"Cmd.execute none (Cmd.command (P.storeExecutable d) []) []"#,
    ] {
        reject(&src(expr), "cannot establish evidence");
    }
}

#[test]
fn executable_links_keep_the_object_and_library_indices() {
    let src = |link: &str| {
        format!(
            r#"!{{ P = "Std/Path.nk", C = "Std/C.nk", T = "Std/Platform.nk" }}
host = T.Linux T.X86_64
arm = T.Linux T.AArch64
example = (exe : P.Path P.Store P.Executable)
       => (local : C.LocalObject arm C.C C.Ordinary) => (stored : Ref (C.ObjectFile arm C.C C.PIC)) => {{
  cc = C.ccAt host arm exe C.defaults;
  native = C.ccAt host host exe C.defaults;
  cxx = C.cxxAt host arm exe C.cxxDefaults;
  {link}
}}
main = 0"#
        )
    };
    for (function, args) in [
        ("C.localLinkCommand", "local"),
        ("C.linkStored", r#""app" stored"#),
        ("C.linkStoredObjects", r#""app" stored [stored]"#),
    ] {
        let link = |driver, libs| src(&format!("{function} {driver} {args} {libs}"));
        check(&link("cc", "[C.math arm]")).unwrap();
        for wrong in ["native", "cxx"] {
            reject(&link(wrong, "[]"), "Type mismatch");
        }
        reject(&link("cc", "[C.math host]"), "Type mismatch");
    }
}

#[test]
fn persistent_link_checks_target_language_and_relocation() {
    let src = |body: &str| {
        format!(
            r#"!{{ Object = "Std/Object.nk", P = "Std/Path.nk", C = "Std/C.nk", T = "Std/Platform.nk", B = "Std/Build.nk" }}
host = T.Linux T.X86_64
arm = T.Linux T.AArch64
example = (s : Object.StoreRef) => {{
  cc = C.ccAt host arm (P.bin (P.artifact (refStore s)) "cross") C.defaults;
  obj = B.provided (C.objectSpec arm C.C C.PIC) s;
  {body}
}}
main = 0"#
        )
    };
    for link in [r#"C.linkShared cc "lib""#, "C.sharedCommand cc"] {
        check(&src(&format!("{link} [obj]"))).unwrap();
        for wrong in ["host C.C C.PIC", "arm C.Cxx C.PIC", "arm C.C C.Ordinary"] {
            reject(
                &src(&format!("{link} [B.provided (C.objectSpec {wrong}) s]")),
                "Type mismatch",
            );
        }
    }
    for wrong in ["host C.C C.PIC", "arm C.Cxx C.PIC", "arm C.C C.Ordinary"] {
        reject(
            &src(&format!(
                r#"C.linkStoredObjects cc "app" obj [B.provided (C.objectSpec {wrong}) s] []"#
            )),
            "Type mismatch",
        );
    }
    reject(
        &src("bind (C.source C.Cxx s \"A\") (C.compileStoredPIC cc)"),
        "Type mismatch",
    );
}

#[test]
fn text_builders_keep_empty_fields_and_decimal_carries() {
    assert_eq!(
        eval(
            r#"!{ T = "Std/Text.nk", L = "Std/List.nk" }
main = [T.join "," [], T.join "," ["one"], T.join ":" ["", "a", "", ""],
        T.join "/" (L.map T.decimal [0, 9, 10, 99, 100, 1024])]"#,
        ),
        r#"["", "one", ":a::", "0/9/10/99/100/1024"]"#
    );
}

#[test]
fn text_join_retains_named_outputs_in_fields_and_separator() {
    use naktam_eval::{Part, Ref};
    let src = r#"!{ B = "Std/Build.nk", T = "Std/Text.nk" }
main = {
  dep = B.allocate evidence { name = "lib", system = "x86_64-linux", builder = "cc",
                              args = [], outputs = ["out", "dev"] };
  joined = T.join (output dep "dev").path [dep.out, "", dep.out];
  pure { default = B.allocate evidence (B.recipe "x86_64-linux" "app" "cc" [joined]) }
}"#;
    let graph = naktam_eval::graph(&check(src).unwrap()).unwrap();
    let parts: Vec<_> = graph.nodes[1].args[0]
        .iter()
        .filter(|p| !matches!(p, Part::Literal(_)))
        .cloned()
        .collect();
    let dev = Part::Named {
        drv: Ref::Node(0),
        name: "dev".into(),
    };
    let out = Part::Output(Ref::Node(0));
    assert_eq!(parts, [out.clone(), dev.clone(), dev, out]);
}

#[test]
fn record_encoders_visit_wide_rows_and_require_every_field() {
    let src = r#"!{ R = "Std/RecordGadt.nk", T = "Std/Text.nk", L = "Std/List.nk" }
number : R.Encode Nat Text
number = { encode = T.decimal }
flag : R.Encode Bool Text
flag = { encode = \{ True => "yes"; False => "no"; } }
main = {
  row = { a = 1, b = True, c = 2, d = False, e = 3, f = 4, g = 5, h = 6, i = 7 };
  T.join "," (L.map (x => "${x.key}=${x.value}") (R.fields Text row))
}"#;
    assert_eq!(eval(src), r#""a=1,b=yes,c=2,d=no,e=3,f=4,g=5,h=6,i=7""#);
    reject(&src.replace("i = 7", "i = Just 7"), "no implementation");
}

#[test]
fn text_index_is_exact_and_preserves_duplicate_order() {
    let src = r#"!{ I = "Std/TextIndex.nk", L = "Std/List.nk" }
main = {
  keys = [[], [""], ["a"], ["a", ""], ["a", "b"], ["a", "b"], ["雪", "x"]];
  values = L.zipWith (key => value => { key = I.key key, value }) keys [0, 1, 2, 3, 4, 5, 6];
  index = I.groupBy (entry => entry.key) values;
  L.map (key => L.map (entry => entry.value) (I.lookup (I.key key) index)) keys
}"#;
    assert_eq!(eval(src), "[[0], [1], [2], [3], [4, 5], [4, 5], [6]]");
}

#[test]
fn text_index_maps_each_group_at_its_last_occurrence() {
    let src = r#"!{ I = "Std/TextIndex.nk", L = "Std/List.nk" }
Item = { key : List Text, f : Nat -> Nat }
main = {
  rows : List Item = L.zipWith (key => n => { key, f = x => x + n })
    [["ab", "c"], ["a", "bc"], [], ["ab", "c"], [""], [], ["雪"]] [0,1,2,3,4,5,6];
  render = (last : Item) => (all : List Item) => listCons (last.f 10) (L.map (x => x.f 0) all);
  I.mapGroups ((row : Item) => I.key row.key) render rows
}"#;
    assert_eq!(
        eval(src),
        "[[11, 1], [13, 0, 3], [14, 4], [15, 2, 5], [16, 6]]"
    );
    // More than 32 different key lengths leave a mixed fallback leaf.
    let skewed = r#"!{ I = "Std/TextIndex.nk", L = "Std/List.nk" }
main = {
  key = (n : Nat) => I.key [foldNat "" (i => s => "a${s}") n];
  rows = foldNat [0, 1, 0] (i => xs => listCons i xs) 40;
  groups = I.mapGroups key (n => xs => L.length xs) rows;
  [L.length groups, L.sum groups]
}"#;
    assert_eq!(eval(skewed), "[40, 43]");
    assert_eq!(
        eval(
            r#"!{ I = "Std/TextIndex.nk" }
main = I.mapGroups (s => I.key [s]) (s => xs => s) []"#
        ),
        "[]"
    );
}

#[test]
fn decimal_formats_large_naturals_without_unary_iteration() {
    assert_eq!(
        eval("!{ T = \"Std/Text.nk\" }\nmain = T.decimal (10 ^ 20 + 123)"),
        format!("\"1{}123\"", "0".repeat(17))
    );
}
