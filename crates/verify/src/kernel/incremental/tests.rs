use super::*;
use naktam_kernel::testing::body_reads;

#[test]
fn edits_preserve_the_unchanged_prefix() {
    let src = r#"value : Nat
value = 4
lemma : value === 4
lemma = Refl
consumer : value === 4
consumer = lemma
unrelated : 4 === 4
unrelated = Refl
main = value
"#;
    let mut session = Session::default();
    for (edit, reused, valid) in [
        (src.to_owned(), 0, true),
        (src.to_owned(), 9, true),
        (
            src.replace("unrelated = Refl", "unrelated = evidence"),
            7,
            true,
        ),
        (
            src.replace("lemma = Refl", "lemma = sym (sym Refl)"),
            3,
            true,
        ),
        (src.replace("value = 4", "value = 5"), 1, false),
        (
            src.replace("unrelated : 4", "unrelated : 5")
                .replace("lemma = Refl", "lemma = sym (sym Refl)"),
            6,
            false,
        ),
        (
            src.replace("lemma = Refl", "lemma = sym (sym Refl)"),
            9,
            true,
        ),
    ] {
        let p = bundled(&edit).unwrap();
        let run = session.check(&p);
        agrees(&session, &p, &run);
        assert_eq!(run.prefix, reused);
        assert_eq!(run.result.is_ok(), valid);
    }
}

#[test]
fn changed_context_and_deleted_declarations_do_not_survive() {
    let mut session = Session::default();
    let mut p = bundled("answer = 4\nold = 2\nmain = answer").unwrap();
    let first = session.check(&p);
    agrees(&session, &p, &first);
    p.keys.push("tool".into());
    let run = session.check(&p);
    agrees(&session, &p, &run);
    assert_eq!(run.reused, 0);
    p.stores
        .insert("tool".into(), naktam_core::StoreInput::Direct);
    let run = session.check(&p);
    agrees(&session, &p, &run);
    assert_eq!(run.reused, 0);
    p.dictionary_imports
        .entry(String::new())
        .or_default()
        .insert("Unused.instance".into());
    let run = session.check(&p);
    agrees(&session, &p, &run);
    assert_eq!(run.reused, 0);
    p.items.remove(1);
    let run = session.check(&p);
    agrees(&session, &p, &run);
    assert_eq!(run.reused, 1);
    assert!(!run.result.unwrap().definitions.contains_key("old"));
}

#[test]
fn indexed_family_state_matches_after_every_cut() {
    let src = include_str!("../../../../../tests/transport.nk");
    let program = bundled(src).unwrap();
    let mut session = Session::default();
    // Re-elaborate every possible suffix, including one starting with the
    // body of a signed definition and one starting just after a data family.
    for cut in 0..program.items.len() {
        let mut edited = program.clone();
        edited.items[cut].name_span.start += 1;
        let run = session.check_with(&edited, Reuse::Prefix);
        agrees(&session, &edited, &run);
        assert!(run.result.is_ok());
        assert_eq!(run.reused, cut);
        let reverted = session.check_with(&program, Reuse::Prefix);
        agrees(&session, &program, &reverted);
        assert_eq!(reverted.reused, cut);
    }
}

#[test]
fn a_moved_import_keeps_its_bindings_but_not_stale_diagnostics() {
    use naktam_db::{Database, Workspace, link};
    let mut db = Database::default();
    let ws = Workspace::new(&db, BTreeMap::new());
    let library = r#"Equal : Type -> Type
Equal = a => { equal : a -> a -> Bool }
same : @{a : Type} -> ?{eq : Equal a} -> a -> a -> Bool
same = x => y => eq.equal x y
nat : Equal Nat
nat = { equal = x => y => x == y }
{ same, nat }"#;
    ws.put(&mut db, "Lib.nk".into(), library.into(), vec![]);
    let mut session = Session::default();
    for (args, reused, valid) in [
        ("1 2", 0, true),
        ("123 4", 6, true),
        ("1 True", 6, false),
        ("3 4", 6, true),
    ] {
        let text = format!("!{{ L = \"Lib.nk\" }}\nmain = L.same {args}");
        let root = ws.put(&mut db, "main.nk".into(), text, vec![]);
        let p = link(&db, ws, root).program.as_ref().unwrap();
        let run = session.check(p);
        agrees(&session, p, &run);
        assert_eq!(run.reused, reused);
        assert_eq!(run.result.is_ok(), valid);
    }
}

#[test]
fn a_suffix_cannot_prewarm_the_prefix() {
    let src = r#"tools = listCons "cc" ["ld"]
firstLaw : tools === ["cc", "ld"]
firstLaw = Refl
extra = listCons "a" ["b"]
secondLaw : extra === ["a", "b"]
secondLaw = Refl
main = 4"#;
    let mut session = Session::default();
    let p = bundled(src).unwrap();
    let run = session.check(&p);
    agrees(&session, &p, &run);
    assert!(run.result.is_ok());
    let marks = &session.0.as_ref().unwrap().marks;
    let first = marks.partition_point(|&(_, n)| n == 0);
    assert!(first < 3 && marks[2].1 < marks[5].1);
    let edit = bundled(&src.replace("\"a\"", "\"z\"")).unwrap();
    let run = session.check(&edit);
    agrees(&session, &edit, &run);
    assert!(run.result.is_ok());
    assert_eq!(run.reused, 3);
    let late = bundled(
        &src.replace("\"a\"", "\"z\"")
            .replace("main = 4", "main = 5"),
    )
    .unwrap();
    let run = session.check(&late);
    agrees(&session, &late, &run);
    assert_eq!(run.reused, 6);
}

#[test]
fn adding_a_candidate_invalidates_unchanged_search() {
    let src = r#"
Equal : Type -> Type
Equal = a => { equal : a -> a -> Bool }
same : @{a : Type} -> ?{eq : Equal a} -> a -> a -> Bool
same = x => y => eq.equal x y
nat : Equal Nat
nat = { equal = x => y => x == y }
main = same 1 2
"#;
    let p = bundled(src).unwrap();
    let mut session = Session::default();
    let run = session.check(&p);
    agrees(&session, &p, &run);
    let changed =
        bundled(&src.replace("main =", "other : Equal Nat\nother = nat\nmain =")).unwrap();
    let run = session.check(&changed);
    assert_eq!(run.reused, 6);
    agrees(&session, &changed, &run);
    assert!(
        run.result.unwrap_err()[0]
            .to_string()
            .contains("ambiguous implementation")
    );
    let run = session.check(&p);
    assert_eq!(run.reused, 7);
    agrees(&session, &p, &run);
}

#[test]
fn even_a_cache_hit_is_untrusted() {
    let p = bundled("lemma : 1 === 1\nlemma = Refl\nmain = 4").unwrap();
    let mut session = Session::default();
    assert!(session.check(&p).result.is_ok());
    session
        .0
        .as_mut()
        .unwrap()
        .state
        .defs
        .insert("lemma".into(), Nat(1u8.into()));
    // Reject the forged proof on both the direct and reconstructed paths.
    for policy in [Reuse::Reads, Reuse::Prefix] {
        let run = session.check_with(&p, policy);
        assert_eq!(run.reused, p.items.len());
        assert_eq!(run.replayed, 2);
        assert!(
            run.result.unwrap_err()[0]
                .to_string()
                .contains("core check failed")
        );
    }
}

#[test]
fn rejoin_after_equal_bodies_but_stop_at_a_real_change() {
    let source =
        "v = 4\nproofA : v === 4\nproofA = Refl\nw = 8\nproofB : w === 8\nproofB = Refl\nmain = w";
    let mut session = Session::default();
    let first = bundled(source).unwrap();
    assert!(session.check(&first).result.is_ok());
    // Distinct syntax, identical proposed literal and no new IDs. Neither
    // change should force the intervening proof or the rest of the program.
    let both = source
        .replace("v = 4", "v = { 4 }")
        .replace("w = 8", "w = { 8 }");
    let edited = bundled(&both).unwrap();
    let run = session.check(&edited);
    agrees(&session, &edited, &run);
    assert_eq!((run.prefix, run.reused), (0, 5));
    assert!(run.result.is_ok());
    // A real change after a successful rejoin must still invalidate proofB.
    let bad = bundled(&source.replace("w = 8", "w = 9")).unwrap();
    let run = session.check(&bad);
    agrees(&session, &bad, &run);
    // The signature mentions w but only the proof body needs its value.
    assert_eq!((run.prefix, run.reused), (0, 3));
    assert!(run.result.is_err());
    let run = session.check(&edited);
    agrees(&session, &edited, &run);
    assert_eq!(run.reused, 7);
}

#[test]
fn proof_statements_alone_do_not_allow_rejoining() {
    let source = "p : 1 === 1\np = Refl\nq : 1 === 1\nq = p\nmain = 4";
    let mut session = Session::default();
    let p = bundled(source).unwrap();
    assert!(session.check(&p).result.is_ok());
    let edited = bundled(&source.replace("p = Refl", "p = sym Refl")).unwrap();
    let run = session.check_with(&edited, Reuse::Equal);
    agrees(&session, &edited, &run);
    assert!(run.result.is_ok());
    assert_eq!((run.prefix, run.reused), (1, 1));
    // The body did change, but q only uses p as a witness, not by reduction.
    assert!(!session.0.as_ref().unwrap().reads[3].bodies.contains("p"));
    let run = session.check(&p);
    agrees(&session, &p, &run);
    assert_eq!((run.prefix, run.reused), (1, 4));
}

#[test]
fn changed_signatures_preserve_classification_and_failure_suppression() {
    let src = "answer : Nat\nanswer = 4\np : answer === 4\np = Refl\nmain = answer";
    let mut session = Session::default();
    let p = bundled(src).unwrap();
    assert!(session.check(&p).result.is_ok());
    let edit = bundled(
        &src.replace(": Nat", ":   Nat")
            .replace(": answer", ":   answer"),
    )
    .unwrap();
    let run = session.check(&edit);
    agrees(&session, &edit, &run);
    assert_eq!((run.prefix, run.reused), (0, 3));
    for change in ["Bool", "4"] {
        let bad = bundled(&src.replace(": Nat", &format!(": {change}"))).unwrap();
        let run = session.check(&bad);
        agrees(&session, &bad, &run);
        assert!(run.result.is_err());
        assert_eq!(run.reused, 0);
    }
}

#[test]
fn rebase_both_directions_across_families_dictionaries_and_proofs() {
    let src = format!(
        "{}\n{}",
        r#"identity : @{a : Type} -> a -> a
identity = x => x
Equal : Type -> Type
Equal = a => { equal : a -> a -> Bool }
sameNat : @{a : Type} -> ?{eq : Equal a} -> a -> a -> Bool
sameNat = x => y => eq.equal x y
nat : Equal Nat
nat = { equal = x => y => x == y }
example = sameNat (identity 1) 2"#,
        include_str!("../../../../../tests/transport.nk")
    );
    let mut session = Session::default();
    let p = bundled(&src).unwrap();
    let edit = bundled(&src.replace("identity = x => x", "identity = { x => x }")).unwrap();
    let first = session.check(&p);
    agrees(&session, &p, &first);
    assert!(first.result.is_ok());
    let mark = session.0.as_ref().unwrap().marks[1];
    for (current, original) in [(&edit, false), (&p, true)] {
        let run = session.check(current);
        agrees(&session, current, &run);
        assert!(run.result.is_ok());
        assert_eq!((run.prefix, run.reused), (1, p.items.len() - 1));
        let after = session.0.as_ref().unwrap().marks[1];
        assert_eq!(mark == after, original);
    }
    let bad = bundled(
        &src.replace("identity = x => x", "identity = { x => x }")
            .replace("head xs === 7", "head xs === 8"),
    )
    .unwrap();
    let run = session.check(&bad);
    agrees(&session, &bad, &run);
    assert!(run.result.is_err());
    assert!(run.reused > 10);
}

#[test]
fn rejoin_at_a_warming_header_checks_cache_mode_key_and_value() {
    let src = r#"tools = listCons "cc" ["ld"]
firstLaw : tools === ["cc", "ld"]
firstLaw = Refl
main = 4"#;
    let p = bundled(src).unwrap();
    let mut session = Session::default();
    assert!(session.check(&p).result.is_ok());
    let old = session.0.as_ref().unwrap();
    let i = old.marks.partition_point(|&(_, n)| n == 0);
    assert!(i < 3);
    let mut edited = p.clone();
    edited.items[i].name_span.start += 1;
    let run = session.check(&edited);
    agrees(&session, &edited, &run);
    assert_eq!(run.reused, p.items.len() - 1);
    // A corrupted snapshot with the right number of warmed entries is not
    // evidence of equality. The changed header must recompute this literal.
    let old = session.0.as_mut().unwrap();
    let mode = old
        .list_origins
        .iter()
        .position(|m| m.get("tools") == Some(&i))
        .unwrap();
    let lists = if mode == 0 {
        old.state.text_lists.get_mut()
    } else {
        &mut old.simplified_lists
    };
    lists.insert("tools".into(), List(vec![]));
    let run = session.check_with(&p, Reuse::Equal);
    agrees(&session, &p, &run);
    assert_eq!(run.reused, i);
}

#[test]
fn compose_opposite_cursor_shifts_and_preserve_intervening_ids() {
    let a = "f : @{a : Type} -> a -> a
f = x => x
v = f 1
g : @{a : Type} -> a -> a
g = { y => y }
law : g v === 1
law = Refl
main = g v";
    let b = a
        .replace("x => x", "{ x => x }")
        .replace("{ y => y }", "y => y");
    let mut session = Session::default();
    let first = bundled(a).unwrap();
    let second = bundled(&b).unwrap();
    assert!(session.check(&first).result.is_ok());
    for program in [&second, &first] {
        let before = session.0.as_ref().unwrap().marks.clone();
        let run = session.check(program);
        agrees(&session, program, &run);
        assert!(run.result.is_ok());
        assert_eq!((run.prefix, run.reused), (1, program.items.len() - 2));
        let after = &session.0.as_ref().unwrap().marks;
        assert_ne!(before[1], after[1]);
        assert_eq!(before[4], after[4]);
    }
}

#[test]
fn rebase_does_not_guess_missing_ids_generated_names_or_overflow() {
    let mut ids = Rebase::default();
    let old = Lam(11, "x".into(), Box::new(Local(11, "x".into())));
    let new = Lam(12, "x".into(), Box::new(Local(12, "x".into())));
    ids.extend(10, 14, 16, &[(&old, &new)]).unwrap();
    assert_eq!(ids.term(&old), Some(new));
    assert_eq!(ids.id(10), Some(10));
    assert_eq!(ids.id(13), None);
    assert_eq!(ids.id(14), None);
    assert_eq!(ids.cursor(14), Some(16));
    assert_eq!(ids.id(15), Some(17));
    assert_eq!(ids.id(Id::MAX), None);
    assert_eq!(ids.term(&Local(15, "_15".into())), None);
    assert_eq!(ids.term(&Meta(15)), None);
}

#[test]
fn visibility_changes_can_select_a_different_well_typed_dictionary() {
    use naktam_db::{Database, Workspace, link};
    let mut db = Database::default();
    let ws = Workspace::new(&db, BTreeMap::new());
    let library = r#"Equal : Type -> Type
Equal = a => { equal : a -> a -> Bool }
same : @{a : Type} -> ?{eq : Equal a} -> a -> a -> Bool
same = x => y => eq.equal x y
nat : Equal Nat
nat = { equal = x => y => x == y }
alt : Equal Nat
alt = { equal = x => y => True }
{ same, nat }"#;
    let dep = ws.put(&mut db, "Lib.nk".into(), library.into(), vec![]);
    let root = ws.put(
        &mut db,
        "main.nk".into(),
        "!{ L = \"Lib.nk\" }\nmain = L.same 1 2".into(),
        vec![],
    );
    let p = link(&db, ws, root).program.as_ref().unwrap().clone();
    let mut session = Session::default();
    assert!(session.check(&p).result.is_ok());
    dep.edit(&mut db, library.replace("same, nat", "same, alt"));
    let changed = link(&db, ws, root).program.as_ref().unwrap();
    assert_eq!(p.items, changed.items);
    assert_ne!(p.dictionary_imports, changed.dictionary_imports);
    // Negative control: replay checks the proposed choice, not whether it
    // was selected by the current source. A stale choice still typechecks.
    let (mut old, kernel) = PRELUDE.with(|base| (base.prelude_context(), base.kernel()));
    old.builtin = false;
    old.elaborate(&p);
    assert!(old.report.errors.is_empty());
    let stale = kernel.recheck(&old.submission(changed)).unwrap();
    assert!(stale.definitions["main"].references_global("Lib.nat"));
    let run = session.check(changed);
    agrees(&session, changed, &run);
    assert_eq!(run.reused, 8);
    assert!(run.result.unwrap().definitions["main"].references_global("Lib.alt"));
    // A new competitor must also invalidate the old success.
    dep.edit(&mut db, library.replace("same, nat", "same, nat, alt"));
    let ambiguous = link(&db, ws, root).program.as_ref().unwrap();
    let run = session.check(ambiguous);
    agrees(&session, ambiguous, &run);
    assert_eq!(run.reused, 8);
    assert!(
        run.result.unwrap_err()[0]
            .to_string()
            .contains("ambiguous implementation")
    );
}

#[test]
fn a_reference_is_not_a_body_read_but_conversion_is() {
    let source = "n = 4\nspare = 7\nalias = n\nlaw : alias === 4\nlaw = Refl\nmain = alias";
    let p = bundled(source).unwrap();
    let mut session = Session::default();
    assert!(session.check(&p).result.is_ok());
    let old = session.0.as_ref().unwrap();
    assert!(old.state.defs["alias"].references_global("n"));
    assert!(!old.reads[2].bodies.contains("n"));
    assert!(old.reads[4].bodies.contains("n"));
    let bad = bundled(&source.replace("n = 4", "n = 5")).unwrap();
    let run = session.check(&bad);
    agrees(&session, &bad, &run);
    assert!(run.result.is_err());
    assert_eq!(run.replayed, 0);
    assert!(run.reused >= 2);
    let fixed = bundled(&source.replace('4', "5")).unwrap();
    let run = session.check(&fixed);
    agrees(&session, &fixed, &run);
    assert!(run.result.is_ok());
    assert_eq!(run.reused, 2); // a changed signature still stops reuse
}

#[test]
fn distinct_body_with_private_binders_reuses_non_readers_in_both_directions() {
    let plain = "n = 4\nkeep : @{a : Type} -> a -> a\nkeep = x => x\nmain = keep n";
    let a = bundled(plain).unwrap();
    let b = bundled(&plain.replace("n = 4", "n = { m = 5; m }")).unwrap();
    let mut session = Session::default();
    assert!(session.check(&a).result.is_ok());
    for p in [&b, &a] {
        let run = session.check(p);
        agrees(&session, p, &run);
        assert!(run.result.is_ok());
        assert_eq!((run.prefix, run.reused), (0, 3));
    }
}

#[test]
fn alias_and_dictionary_lookups_record_misses_and_intermediate_names() {
    let mut env = Checker::default();
    env.defs.insert("A".into(), c("B"));
    env.defs.insert("B".into(), c("C"));
    let reads = body_reads(|| {
        let header = naktam_kernel::testing::header();
        assert_eq!(env.expose_alias(&c("A")), c("C"));
        drop(header);
        let _header = naktam_kernel::testing::header();
        assert!(!dictionary::record_family(Bodies::new(&env), "A"));
    });
    let expected = BTreeSet::from(["A".to_owned(), "B".into(), "C".into()]);
    assert_eq!(reads, [expected.clone(), expected]);
}

#[test]
fn keyed_access_observes_misses_and_cache_hits_but_not_membership_or_writes() {
    let mut env = Checker::default();
    let items = List(vec![Text("cc".into())]);
    let (reads, samples) = observe(|| {
        body_reads(|| {
            {
                let _header = naktam_kernel::testing::header();
                env.define("tools".into(), c("source"));
                env.define("source".into(), items.clone());
                assert!(Bodies::new(&env).contains("tools"));
                assert!(Bodies::new(&env).get("absent").is_none());
            }
            for _ in 0..2 {
                let _header = naktam_kernel::testing::header();
                assert_eq!(env.nf(&c("tools")), items);
            }
        })
    });
    assert_eq!(
        reads,
        [
            BTreeSet::from(["absent".into()]),
            BTreeSet::from(["tools".into(), "source".into()]),
            BTreeSet::from(["tools".into()])
        ]
    );
    assert_eq!(samples.len(), 3);
    assert!(samples[1].unfolded.contains("tools"));
    assert!(samples[2].unfolded.is_empty());
}

#[test]
#[should_panic(expected = "body read outside a header")]
fn a_late_read_cannot_be_attributed_to_the_previous_header() {
    let env = Checker::default();
    body_reads(|| {
        drop(naktam_kernel::testing::header());
        Bodies::new(&env).get("late");
    });
}

#[test]
fn candidate_registration_is_an_effect_even_if_the_type_stays_the_same() {
    let src = "R : Type\nR = { x : Nat }\nD : Type\nD = R\nd : D\nd = { x = 4 }\nmain = 7";
    let mut session = Session::default();
    let p = bundled(src).unwrap();
    assert!(session.check(&p).result.is_ok());
    let old = session.0.as_ref().unwrap();
    assert_eq!(old.registrations["d"], "D");
    assert!(old.reads[5].bodies.contains("D"));
    let ty = old.globals["d"].ty.clone();
    // Record classification follows nominal aliases, not arbitrary beta steps.
    let edit = bundled(&src.replace("D = R", "D = { t = R; t }")).unwrap();
    let run = session.check(&edit);
    agrees(&session, &edit, &run);
    assert!(run.result.is_ok());
    let new = session.0.as_ref().unwrap();
    assert_eq!(new.globals["d"].ty, ty);
    assert!(!new.registrations.contains_key("d"));
    assert!(run.reused <= 4);
}

#[test]
fn a_changed_branch_replaces_the_read_set_even_when_the_proof_is_identical() {
    let src = "flag = True
leftValue = 4
rightValue = 4
pick : Bool -> Nat -> Nat
pick = \\{ True => dummy => leftValue; False => dummy => rightValue; }
law : pick flag 0 === 4
law = Refl
main = 7";
    let mut session = Session::default();
    for (flag, active, inactive) in [
        ("True", "leftValue", "rightValue"),
        ("False", "rightValue", "leftValue"),
    ] {
        let edit = src.replacen("True", flag, 1);
        let p = bundled(&edit).unwrap();
        let run = session.check(&p);
        agrees(&session, &p, &run);
        assert!(run.result.is_ok());
        let reads = &session.0.as_ref().unwrap().reads[6].bodies;
        assert!(
            reads.contains("flag") && reads.contains(active),
            "{reads:?}"
        );
        assert!(!reads.contains(inactive), "{reads:?}");
        let bad =
            bundled(&edit.replace(&format!("{active} = 4"), &format!("{active} = 5"))).unwrap();
        let run = session.check(&bad);
        agrees(&session, &bad, &run);
        assert!(run.result.is_err());
        assert_eq!(run.replayed, 0);
    }
}

#[test]
fn changing_a_cached_alias_invalidates_hits_that_never_saw_its_source() {
    let src = r#"leaf = listCons "a" ["b"]
tools = leaf
warm : tools === tools
warm = Refl
spare = 8
check : tools === ["a", "b"]
check = Refl
main = 5"#;
    let p = bundled(src).unwrap();
    let mut session = Session::default();
    assert!(session.check(&p).result.is_ok());
    let old = session.0.as_ref().unwrap();
    assert!(old.reads[3].bodies.contains("leaf"));
    assert!(old.reads[6].bodies.contains("tools") && !old.reads[6].bodies.contains("leaf"));
    let bad = bundled(&src.replacen("\"a\"", "\"z\"", 1)).unwrap();
    let run = session.check(&bad);
    agrees(&session, &bad, &run);
    assert!(run.result.is_err());
    assert_eq!(run.replayed, 0);
    assert_eq!(run.reused, 4);
}

#[test]
fn unchanged_family_syntax_can_generate_different_eliminators() {
    let src = "Alias = Nat\nBoxed ::= { Pack : Alias -> Boxed; }\nmain = 4";
    let mut session = Session::default();
    let p = bundled(src).unwrap();
    assert!(session.check(&p).result.is_ok());
    assert!(
        session.0.as_ref().unwrap().reads[1]
            .bodies
            .contains("Alias")
    );
    let same = bundled(&src.replace("Nat", "{ t = Nat; t }")).unwrap();
    let run = session.check(&same);
    agrees(&session, &same, &run);
    assert!(run.result.is_ok());
    assert_eq!(run.reused, 1);
    let other = bundled(&src.replace("Nat", "Bool")).unwrap();
    let run = session.check(&other);
    agrees(&session, &other, &run);
    assert!(run.result.is_ok());
    assert_eq!(run.reused, 1);
    assert_eq!(run.suffix, 0);
}

#[test]
fn payload_changes_recheck_constructor_and_alias_types_in_both_directions() {
    let src = "Boxed ::= { Pack : Nat -> Boxed; }
make = Pack
keep : Boxed -> Boxed
keep = x => x
alias = make
main = 7";
    let nat = bundled(src).unwrap();
    let boolean = bundled(&src.replace("Nat", "Bool")).unwrap();
    let mut session = Session::default();
    assert!(session.check(&nat).result.is_ok());
    for p in [&boolean, &nat] {
        let run = session.check(p);
        agrees(&session, p, &run);
        assert!(run.result.is_ok());
        // Both constructor aliases need fresh inferred types. Neither the
        // abstract identity function nor main inspects the representation.
        assert_eq!((run.prefix, run.reused, run.suffix), (0, 3, 0));
    }
}

#[test]
fn unrelated_payload_does_not_invalidate_a_probed_match() {
    // The alias forces lowering to normalize the domain and validate the
    // resulting recursor application in a disposable kernel.
    let src = r"Boxed ::= { Pack : Nat -> Boxed; }
Flag : Type
Flag = Bool
pick : Flag -> Nat
pick = \{ True => 1; False => 2; }
main = pick True";
    let nat = bundled(src).unwrap();
    let boolean = bundled(&src.replace("Nat -> Boxed", "Bool -> Boxed")).unwrap();
    let mut session = Session::default();
    assert!(session.check(&nat).result.is_ok());
    let reads = &session.0.as_ref().unwrap().globals.reads[4];
    assert!(
        reads.intersects(&BTreeSet::from(["recBool".into()])),
        "{reads:?}"
    );
    assert!(!reads.intersects(&BTreeSet::from(["Pack".into()])));
    for p in [&boolean, &nat] {
        let run = session.check(p);
        agrees(&session, p, &run);
        assert!(run.result.is_ok());
        assert_eq!(run.rechecked, [0]);
        assert_eq!(run.reused, p.items.len() - 1);
    }
}

#[test]
fn edited_payload_rejects_stale_introductions_patterns_and_handlers() {
    for use_site in [
        "made = Pack 4",
        "read : Boxed -> Nat\nread = \\{ Pack x => x + 1; }",
        "read : Boxed -> Nat\nread = b => foldBoxed (x => x + 1) b",
    ] {
        let src =
            format!("Boxed ::= {{ Pack : Nat -> Boxed; }}\nspare = 3\n{use_site}\nmain = spare");
        let mut session = Session::default();
        let p = bundled(&src).unwrap();
        assert!(session.check(&p).result.is_ok(), "{use_site}");
        let bad = bundled(&src.replace("Nat -> Boxed", "Bool -> Boxed")).unwrap();
        let run = session.check(&bad);
        agrees(&session, &bad, &run);
        assert!(run.result.is_err() && run.replayed == 0, "{use_site}");
        assert!(run.reused >= 1 && run.suffix < bad.items.len() - 1);
        let back = session.check(&p);
        assert_eq!(back.reused, p.items.len());
        agrees(&session, &p, &back);
    }
}

#[test]
fn edited_index_rechecks_a_previously_rejected_dictionary_candidate() {
    let src = r#"At : Text -> Type
At ::= { Left : At "a"; Right : At "b"; }
f : (k : Text) -> ?{d : At k} -> Nat
f = k => 3
main = f "a""#;
    let mut session = Session::default();
    let p = bundled(src).unwrap();
    assert!(session.check(&p).result.is_ok());
    // The proposal didn't use Right. Merely checking references in it
    // would miss the second matching candidate introduced by this edit.
    let bad = bundled(&src.replace("\"b\"", "\"a\"")).unwrap();
    let run = session.check(&bad);
    agrees(&session, &bad, &run);
    assert_eq!(run.rechecked, [1, 4]);
    assert_eq!(run.replayed, 0);
    assert!(
        run.result.unwrap_err()[0]
            .message
            .contains("ambiguous implementation")
    );
}

#[test]
fn renaming_one_branch_rechecks_coverage_but_not_abstract_clients() {
    let src = r"Boxed ::= { Empty : Boxed; Pack : Nat -> Boxed; }
keep : Boxed -> Boxed
keep = x => x
read : Boxed -> Nat
read = \{ Empty => 0; _ => 1; }
main = 4";
    let a = bundled(src).unwrap();
    let b = bundled(&src.replace("Pack", "Wrap")).unwrap();
    let mut session = Session::default();
    assert!(session.check(&a).result.is_ok());
    for p in [&b, &a] {
        let reads = &session.0.as_ref().unwrap().reads;
        assert!(reads[4].layouts.contains("Boxed"));
        assert!(reads[4].layouts.contains("recBoxed"));
        assert!(!reads[2].layouts.contains("Boxed"));
        let run = session.check(p);
        agrees(&session, p, &run);
        assert!(run.result.is_ok());
        assert_eq!(run.rechecked, [0, 4]);
        assert_eq!(run.suffix, 0);
    }
}

#[test]
fn renamed_constructor_cannot_capture_a_later_declaration_or_leave_a_stale_use() {
    for tail in [
        "Taken = 3",
        "made = Pack 3",
        "read : Boxed -> Nat\nread = \\{ Pack x => x; }",
    ] {
        let p = bundled(&format!(
            "Boxed ::= {{ Pack : Nat -> Boxed; }}\nspare = 1\n{tail}\nmain = spare"
        ))
        .unwrap();
        let mut session = Session::default();
        assert!(session.check(&p).result.is_ok());
        // Edit the linked header only: neither a resolver error nor a
        // syntactic edit at the use site should mask a missed dependency.
        let mut bad = p.clone();
        let ItemKind::Data(_, _, ctors) = &mut bad.items[0].kind else {
            unreachable!()
        };
        ctors[0].0 = "Taken".into();
        let run = session.check(&bad);
        agrees(&session, &bad, &run);
        assert!(run.result.is_err() && run.replayed == 0, "{tail}");
        assert_eq!(run.rechecked, [0, bad.items.len() - 2]);
        let back = session.check(&p);
        assert_eq!(back.reused, p.items.len());
        agrees(&session, &p, &back);
    }
}

#[test]
fn renamed_implicit_constructor_replaces_the_choice_in_unchanged_source() {
    let src = r#"At : Text -> Type
At ::= { Here : At "a"; }
f : (k : Text) -> ?{d : At k} -> Nat
f = k => 3
main = f "a""#;
    let a = bundled(src).unwrap();
    let b = bundled(&src.replace("Here", "There")).unwrap();
    let mut session = Session::default();
    assert!(session.check(&a).result.is_ok());
    for (p, expected) in [(&b, "There"), (&a, "Here")] {
        let run = session.check(p);
        agrees(&session, p, &run);
        assert!(run.result.is_ok());
        assert_eq!(run.rechecked, [1, 4]);
        assert!(session.0.as_ref().unwrap().state.defs["main"].references_global(expected));
    }
}

#[test]
fn a_newly_visible_branch_can_compete_without_an_old_type_read() {
    let ambiguous = bundled(
        r#"At : Text -> Type
At ::= { Here : At "a"; There : At "a"; }
f : (k : Text) -> ?{d : At k} -> Nat
f = k => 3
main = f "a""#,
    )
    .unwrap();
    // Hold the linked import scope fixed. Search skips the other namespace
    // *before* looking up the candidate's type or its argument slots.
    let mut unique = ambiguous.clone();
    let ItemKind::Data(_, _, ctors) = &mut unique.items[1].kind else {
        unreachable!()
    };
    ctors[1].0 = "Other.There".into();
    let mut session = Session::default();
    assert!(session.check(&unique).result.is_ok());
    let old = session.0.as_ref().unwrap();
    assert!(old.reads[4].layouts.contains("At"));
    let mut names = BTreeSet::from(["Other.There".into(), "There".into()]);
    names.extend(Elimination::ALL.map(|k| k.name("At")));
    assert!(!old.globals.reads[4].intersects(&names));
    let run = session.check(&ambiguous);
    agrees(&session, &ambiguous, &run);
    assert_eq!(run.rechecked, [1, 4]);
    assert_eq!(run.replayed, 0);
    assert!(
        run.result.unwrap_err()[0]
            .message
            .contains("ambiguous implementation")
    );
}

#[test]
fn constructor_and_primitive_head_misses_are_dependencies() {
    let mut s = PRELUDE.with(Checker::prelude_context);
    let term = c("Future").app(c("True"));
    let reads = header_reads(|| {
        let _header = naktam_kernel::testing::header();
        s.globals.begin();
        assert_eq!(s.nf(&term), term);
        assert!(!s.lowering_candidate(&term, &c("Nat")));
        s.globals.end();
    });
    assert!(reads[0].layouts.contains("Future"));
    assert!(s.globals.reads[0].intersects(&BTreeSet::from(["Future".into()])));
}

#[test]
fn constructor_count_order_and_untracked_layout_changes_stop_reuse() {
    let src = "Boxed ::= { Empty : Boxed; Pack : Nat -> Boxed; }\nspare = 4\nmain = spare";
    let base = bundled(src).unwrap();
    for edit in [
        src.replace("Pack", "Wrap").replace("Empty", "NoneHere"),
        src.replace(
            "Empty : Boxed; Pack : Nat -> Boxed;",
            "Pack : Nat -> Boxed; Empty : Boxed;",
        ),
        src.replace("Empty : Boxed; ", ""),
        src.replace("Nat", "Nat -> Nat"), // arity
        src.replace("Nat", "Boxed"),      // recursive slot
        src.replace("Nat", "Type"),       // type elimination eligibility
    ] {
        let mut session = Session::default();
        assert!(session.check(&base).result.is_ok());
        let p = bundled(&edit).unwrap();
        let run = session.check(&p);
        agrees(&session, &p, &run);
        assert!(run.result.is_ok(), "{edit}: {:?}", run.result.err());
        assert_eq!(run.reused, 0, "{edit}");
        assert!(run.suffix >= 2, "{edit}");
    }
}

#[test]
fn a_consumer_of_a_changed_generated_type_is_checked_again() {
    let src = "Alias = Nat
Boxed ::= { Pack : Alias -> Boxed; }
consume : Boxed -> Nat
consume = b => foldBoxed (x => x + 1) b
main = 7";
    let mut session = Session::default();
    let p = bundled(src).unwrap();
    let first = session.check(&p);
    agrees(&session, &p, &first);
    assert!(first.result.is_ok(), "{:?}", first.result.err());
    let old = session.0.as_ref().unwrap();
    assert!(!old.reads[3].bodies.contains("Alias"));
    assert!(old.globals.reads[3].intersects(&BTreeSet::from(["foldBoxed".into()])));
    let bad = bundled(&src.replace("Alias = Nat", "Alias = Bool")).unwrap();
    let run = session.check(&bad);
    agrees(&session, &bad, &run);
    assert!(run.result.is_err());
    assert_eq!(run.replayed, 0);
    assert_eq!(run.reused, 1); // only the signature of consume
}

#[test]
fn changed_inferred_types_propagate_even_through_identical_alias_bodies() {
    let src = "value = 4\nalias = value\nspare = 7\nmain = alias";
    let mut session = Session::default();
    let p = bundled(src).unwrap();
    assert!(session.check(&p).result.is_ok());
    let edit = bundled(&src.replace("4", "True")).unwrap();
    let run = session.check(&edit);
    agrees(&session, &edit, &run);
    assert!(run.result.is_ok());
    assert_eq!(run.reused, 1);
    assert_eq!(run.types["alias"], "Bool");
    assert_eq!(run.types["main"], "Bool");
    let use_nat = bundled(&src.replace("main = alias", "main = alias + 1")).unwrap();
    let run = session.check(&use_nat);
    agrees(&session, &use_nat, &run);
    assert!(run.result.is_ok());
    let bad = bundled(
        &src.replace("4", "True")
            .replace("main = alias", "main = alias + 1"),
    )
    .unwrap();
    let run = session.check(&bad);
    agrees(&session, &bad, &run);
    assert!(run.result.is_err());
    assert_eq!(run.replayed, 0);
    assert_eq!(run.reused, 1);
}

#[test]
fn failed_signature_after_reuse_suppresses_its_body_without_a_restart() {
    let src = "n = 4\nspare = 7\nv : Nat\nv = 2\nmain = spare";
    let mut session = Session::default();
    let p = bundled(src).unwrap();
    assert!(session.check(&p).result.is_ok());
    let bad = bundled(
        &src.replace("n = 4", "n = 5")
            .replace("v : Nat", "v : 7")
            .replace("v = 2", "v = Refl"),
    )
    .unwrap();
    let run = session.check(&bad);
    agrees(&session, &bad, &run);
    assert_eq!((run.prefix, run.reused, run.replayed), (0, 1, 0));
    assert_eq!(run.result.unwrap_err().len(), 1);
    let back = session.check(&p);
    agrees(&session, &p, &back);
    assert_eq!(back.reused, p.items.len());
}

#[test]
fn profiling_distinguishes_failed_replay_from_export() {
    use naktam_kernel::testing::{compare_substitutions, profile};
    let p = bundled("keep : (x : Nat) -> Nat\nkeep = x => x\nmain = keep 4").unwrap();
    let mut session = Session::default();
    let (run, count) = compare_substitutions(|| session.check(&p));
    assert!(count > 0);
    agrees(&session, &p, &run);
    let old = session.0.as_mut().unwrap();
    let measure = |s: &Snapshot| {
        let submission = Checker::submission_from(&p, &s.state, s.globals.iter());
        profile(PRELUDE.with(Checker::kernel), &submission)
    };
    let (checked, timing) = measure(old);
    let checked = checked.unwrap();
    assert_executable(&checked, run.result.as_ref().unwrap());
    assert!(timing.replay.calls > 0);
    assert_eq!(timing.export.calls, checked.order.len());
    assert!(timing.replay.normalization <= timing.replay.elapsed);
    assert!(timing.export.normalization <= timing.export.elapsed);
    old.state.defs.insert("keep".into(), c("False"));
    let (bad, timing) = measure(old);
    assert!(bad.is_err());
    assert_eq!(timing.export.calls, 0);
    assert!(timing.export.elapsed.is_zero());
}
