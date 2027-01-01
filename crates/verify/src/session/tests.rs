use super::*;
use naktam_db::{Database, Workspace, link};

#[test]
fn restored_rows_share_display_but_not_locations_or_edits() {
    let mut session = CheckSession::default();
    let p = bundled("x : Nat\nx = 1\ny : Nat\ny = x").unwrap();
    let first = session.analyze(&p);
    let mut second = session.analyze(&p);
    assert_eq!(session.reused_headers(), p.items.len());
    assert_eq!(first, second);
    for (old, new) in first.info.iter().zip(&second.info) {
        assert!(!std::ptr::eq(old, new));
        assert!(std::ptr::eq(&old.ty, &new.ty));
    }
    let index = |span: &Span| first.info.iter().position(|r| &r.span == span).unwrap();
    let a = index(&p.items[0].name_span);
    let b = index(&p.items[2].name_span);
    assert!(std::ptr::eq(&first.info[a].ty, &first.info[b].ty));
    assert_ne!(first.info[a].definition, first.info[b].definition);
    second.info[a].ty.clear();
    second.info[a].fields.push("caller".into());
    second.info[a].suggestions.push("caller".into());
    assert_eq!(second.info[b], first.info[b]);
    assert_eq!(first, analyze(&p));
    assert_eq!(first, session.analyze(&p));
}

#[test]
fn saved_editor_rows_are_shared_but_caller_changes_are_not() {
    let mut session = CheckSession::default();
    let p = bundled("x : Nat\nx = 0\ny : Nat\ny = x").unwrap();
    let expected = analyze(&p);
    let mut published = session.analyze(&p);
    assert_eq!(published, expected);
    let saved = &session.last.as_ref().unwrap().editor.as_ref().unwrap().info;
    assert!(std::ptr::eq(&published.info[0], &saved[0]));
    published.info[0].ty.clear();
    published.info[0].span = usize::MAX..usize::MAX;
    published.info[0].definition = Some(99..100);
    published.info.truncate(1);
    assert_eq!(session.analyze(&p), expected);
    assert_eq!(session.reused_headers(), p.items.len());
}

#[test]
fn restored_signature_drops_old_target_on_error_and_relinks_after_repair() {
    let mut session = CheckSession::default();
    let p = bundled("x : Nat\nx = 1").unwrap();
    let original = session.analyze(&p);
    let target = |a: &Analysis| {
        a.info
            .iter()
            .find(|r| r.span == p.items[0].name_span)
            .unwrap()
            .definition
            .clone()
    };
    assert_eq!(target(&original), Some(p.items[1].name_span.clone()));
    let invalid = bundled("x : Nat\n-- bad\nx = True").unwrap();
    let failed = session.analyze(&invalid);
    assert!(!failed.errors.is_empty());
    assert_eq!(session.reused_headers(), 1);
    assert_eq!(failed, analyze(&invalid));
    assert_eq!(target(&failed), Some(invalid.items[1].name_span.clone()));
    // Exercise a prefix cut immediately after the signature, with no
    // corresponding definition to overwrite a stale link.
    let mut short = p.clone();
    short.items.truncate(1);
    let shortened = session.analyze(&short);
    assert_eq!(shortened, analyze(&short));
    assert_eq!(target(&shortened), None);
    let fixed = bundled("x : Nat\n-- moved\nx = 2").unwrap();
    let repaired = session.analyze(&fixed);
    assert_eq!(repaired, analyze(&fixed));
    assert_eq!(target(&repaired), Some(fixed.items[1].name_span.clone()));
    assert_eq!(original, analyze(&p));
}

#[test]
fn signature_links_use_first_exact_row_and_last_available_binding() {
    let mut p = bundled("a : Nat\na = 0\nb : Nat\nb = 1\nc : Nat\nc = 2\nd : Nat\nd = 3").unwrap();
    let mut s = Checker::default();
    s.global("a", c("Nat"), Some(10..11));
    s.global("b", c("Nat"), Some(20..21));
    // Missing c must not obscure b. A present binding with no span does clear a link.
    s.global("d", c("Nat"), None);
    for i in [0, 2, 4] {
        p.items[i].name_span = 1..3;
    }
    p.items[6].name_span = 1..4;
    s.collect_info = true;
    for span in [1..2, 1..3, 1..4, 1..3] {
        s.record(span, &c("Nat"), Some(99..100));
    }
    // The last two rows model exports appended after the last header.
    s.header_marks = Some(vec![]);
    s.editor_marks.push((2, 0));
    s.finish_info(&p);
    let report = std::mem::take(&mut s.report);
    let links = |rows: &[Info]| {
        rows.iter()
            .map(|r| r.definition.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(
        links(&report.info),
        [Some(99..100), Some(20..21), None, Some(99..100)]
    );
    let mut session = CheckSession::default();
    session.save(&p, s, &report);
    let saved = session.last.unwrap().editor.unwrap();
    let mut restored = Vec::new();
    saved.append_rows(&mut restored, 0..saved.marks[0].0);
    assert_eq!(links(&restored), [Some(99..100), None]);
    // A graph join can append headers in a different order, with a
    // destination offset unrelated to the old row indices.
    saved.append_rows(&mut restored, 1..2);
    saved.append_rows(&mut restored, 0..1);
    assert_eq!(links(&restored[2..]), [None, Some(99..100)]);
    assert_eq!(saved.info, report.info);
}

#[test]
fn signature_links_visit_each_row_at_most_once() {
    let source = (0..128)
        .map(|i| format!("x{i} : Nat\nx{i} = {i}\n"))
        .collect::<String>();
    let p = bundled(&source).unwrap();
    let mut session = CheckSession::default();
    for _ in 0..2 {
        SIGNATURE_VISITS.set(0);
        let report = session.analyze(&p);
        assert!(report.errors.is_empty());
        let visits = SIGNATURE_VISITS.get();
        assert!(
            visits > 0 && visits <= report.info.len(),
            "{visits} visits for {} rows",
            report.info.len()
        );
        for pair in p.items.chunks_exact(2) {
            let row = report
                .info
                .iter()
                .find(|row| row.span == pair[0].name_span)
                .unwrap();
            assert_eq!(row.definition.as_ref(), Some(&pair[1].name_span));
        }
    }
}

#[test]
fn changed_and_relocated_editor_prefixes_match_clean_analysis() {
    let mut session = CheckSession::default();
    let mut db = Database::default();
    let ws = Workspace::new(&db, BTreeMap::new());
    let lib = "Box ::= { Pack : Nat -> Box; }\nid : Nat -> Nat\nid = x => x\n{ Box, Pack, id }";
    ws.put(&mut db, "Lib.nk".into(), lib.into(), vec![]);
    let root = ws.put(&mut db, "main.nk".into(), String::new(), vec![]);
    for (i, body) in ["L.id 1", "L.id (L.id 123)", "True", "L.id 2", "L.id 2"]
        .iter()
        .enumerate()
    {
        root.edit(
            &mut db,
            format!("!{{ L = \"Lib.nk\" }}\nx : Nat\nx = {body}\ny = L.Pack x"),
        );
        let p = link(&db, ws, root).program.as_ref().unwrap();
        let expected = analyze(p);
        assert_eq!(expected.errors.is_empty(), i != 2, "{:?}", expected.errors);
        assert_eq!(session.analyze(p), expected);
        if i > 0 {
            assert!(session.reused_headers() >= 3);
        }
        if i == 4 {
            assert_eq!(session.reused_headers(), p.items.len());
        }
    }
}

#[test]
fn even_an_exact_hit_replays_every_header_and_rejects_corrupted_proposals() {
    let mut session = CheckSession::default();
    let p = bundled("value : Nat\nvalue = 4\nlemma : value === 4\nlemma = Refl").unwrap();
    let check = |session: &mut CheckSession| session.verify(p.clone(), VerifyOptions::default());
    check(&mut session).unwrap();
    let (r, timings) = timings::capture(|| check(&mut session));
    r.unwrap();
    assert_eq!(session.reused_headers(), 4);
    assert_eq!(
        timings
            .iter()
            .filter(|s| s.header.is_some() && s.phase == timings::REPLAY)
            .count(),
        4
    );
    session
        .last
        .as_mut()
        .unwrap()
        .state
        .defs
        .insert("lemma".into(), Nat(7u32.into()));
    assert!(check(&mut session).is_err());
    assert_eq!(session.reused_headers(), 4);
}

#[test]
fn shape_changes_and_failed_edits_do_not_leave_stale_bindings() {
    let mut session = CheckSession::default();
    for (text, key, n) in [
        ("x = 1\ny = x", false, 0),
        ("x = 1\ny = x", true, 0),
        ("x = 1\ny = x\nbad : Nat\nbad = True", true, 2),
        ("x = 1\ny = x", true, 2),
        ("x = 1", true, 1),
        ("x = 1\ny = 2", true, 1),
    ] {
        let mut p = bundled(text).unwrap();
        if key {
            p.keys.push("tool".into());
        }
        let clean = verify(p.clone());
        let warm = session.verify(p, VerifyOptions::default());
        assert_eq!(session.reused_headers(), n);
        match (clean, warm) {
            (Ok(a), Ok(b)) => {
                assert_eq!(a.core.definitions, b.core.definitions);
                assert_eq!(a.types, b.types);
            }
            (Err(a), Err(b)) => assert_eq!(diagnostics(a), diagnostics(b)),
            other => panic!("clean and warm disagree: {other:?}"),
        }
    }
}

#[test]
fn replay_log_rechecks_families_entry_and_changed_constructor_sets() {
    let mut session = CheckSession::default();
    let mut db = Database::default();
    let ws = Workspace::new(&db, BTreeMap::new());
    let src = "Box ::= { Pack : Nat -> Box; }\nid : Nat -> Nat\nid = x => x\n{ id }";
    let lib = ws.put(&mut db, "Lib.nk".into(), src.into(), vec![]);
    let root = ws.put(
        &mut db,
        "main.nk".into(),
        "!{ L = \"Lib.nk\" }\nmain = L.id 1".into(),
        vec![],
    );
    for (change, expected) in [(None, 0), (None, 2), (Some("Other"), 0), (None, 2)] {
        if let Some(name) = change {
            lib.edit(&mut db, src.replace("Pack", name));
        }
        let p = link(&db, ws, root).program.as_ref().unwrap();
        let cold = verify(p.clone()).unwrap();
        let (warm, samples) =
            timings::capture(|| session.verify(p.clone(), VerifyOptions::default()).unwrap());
        assert_eq!(session.reinstated_headers(), expected);
        assert!(samples.iter().any(|r| {
            r.phase == timings::REPLAY
                && r.header
                    .as_ref()
                    .is_some_and(|(kind, _)| *kind == timings::DATA)
        }));
        assert!(samples.iter().any(|r| r.phase == timings::REPLAY
            && r.header.as_ref().is_some_and(|(_, name)| name == "main")));
        assert_eq!(warm.core.definitions, cold.core.definitions);
        assert_eq!(warm.core.definition_types, cold.core.definition_types);
        assert_eq!(warm.core.recursors, cold.core.recursors);
        assert_eq!(warm.core.layouts, cold.core.layouts);
        assert_eq!(warm.core.entry, cold.core.entry);
        assert_eq!(warm.core.entry_type, cold.core.entry_type);
        assert_eq!(warm.core.order, cold.core.order);
    }
}

fn siblings(reverse: bool, invalid: bool) -> Program {
    let mut db = Database::default();
    let ws = Workspace::new(&db, BTreeMap::new());
    let mut imports = vec![];
    for (name, src) in [
        ("Left", "id : @{a : Type} -> a -> a\nid = x => x\n{ id }"),
        (
            "Right",
            "Box ::= { Pack : Nat -> Box; }\ninstance : Box\ninstance = Pack 7\nchoose : ?{tag : Box} -> Nat -> Box\nchoose = x => tag\n{ Box, Pack, instance, choose }",
        ),
    ] {
        ws.put(&mut db, format!("/{name}.nk"), src.into(), vec![]);
        imports.push(format!("{name} = \"{name}.nk\""));
    }
    if reverse {
        imports.reverse();
    }
    let n = if invalid { 8 } else { 7 };
    let src = format!(
        "!{{ {} }}\nvalue = Right.choose (Left.id 3)\nproof : value === Right.Pack {n}\nproof = Refl\nmain = value",
        imports.join(", ")
    );
    let root = ws.put(&mut db, "/main.nk".into(), src, vec![]);
    link(&db, ws, root).program.clone().unwrap()
}

#[test]
fn checkpoint_shares_linked_syntax_but_not_subsequent_edits() {
    let mut session = CheckSession::default();
    let mut p = siblings(false, false);
    let expected = siblings(false, false);
    check_using(&p, VerifyOptions::default(), Some(&mut session)).unwrap();
    let saved = &session.last.as_ref().unwrap().source;
    assert!(std::ptr::eq(&p.items[0], &saved.items[0]));
    assert_eq!(saved, &expected);

    // Edit the actual proposed proof's type through a clone of the linked
    // program. Neither the checkpoint nor its replay log can certify it.
    let bad = siblings(false, true);
    let i = p.items.len() - 3;
    assert!(matches!(&p.items[i].kind, ItemKind::Signature(n, _) if n == "proof"));
    p.items[i].kind = bad.items[i].kind.clone();
    assert_eq!(saved, &expected);
    assert_eq!(
        diagnostics(verify(p.clone()).unwrap_err()),
        diagnostics(session.verify(p, VerifyOptions::default()).unwrap_err())
    );
    let saved = &session.last.as_ref().unwrap().source;
    assert_eq!(saved, &expected);
    let mut edited = saved.clone();
    edited.items[0].name_span.start += 1;
    edited.dictionary_imports.clear();
    edited.types.clear();
    edited.constructors.clear();
    edited.export_refs.clear();
    edited.keys.push("doc".into());
    edited.stores.insert(
        "doc".into(),
        naktam_core::StoreInput::Selected("dev".into()),
    );
    assert_eq!(saved, &expected);
    assert_ne!(edited, expected);
    session.verify(expected, VerifyOptions::default()).unwrap();
}

#[test]
fn reordered_imports_match_serial_proposals_replay_and_diagnostics() {
    let mut s = CheckSession::default();
    let options = VerifyOptions::default;
    for (reverse, invalid) in [(false, false), (true, true), (true, false), (false, false)] {
        let p = siblings(reverse, invalid);
        let mut clean = CheckSession::default();
        let expected = clean.verify(p.clone(), options());
        let first = s.last.is_none();
        let result = s.verify(p, options());
        if invalid {
            assert_eq!(
                diagnostics(expected.unwrap_err()),
                diagnostics(result.unwrap_err())
            );
        } else {
            assert_same(&expected.unwrap(), &result.unwrap(), &clean, &s);
        }
        assert_eq!(s.reinstated_headers(), 0);
        assert_eq!(s.reused_headers(), if first { 0 } else { 7 });
    }
}

#[test]
fn graph_requires_identical_module_scope_and_cold_literal_caches() {
    let mut session = CheckSession::default();
    session
        .verify(siblings(false, false), VerifyOptions::default())
        .unwrap();
    let next = siblings(true, false);
    let plan = |old: &Checkpoint, p: &Program| graph::Plan::new(old, p).is_some();
    let old = session.last.as_mut().unwrap();
    assert!(plan(old, &next));
    let mut scope = next.clone();
    scope
        .dictionary_imports
        .entry(modules::owner(&next.items[0]).into())
        .or_default()
        .insert("Other.unseen".into());
    // The other independent module can still rejoin, but not the one whose
    // visible scope changed.
    let mut scoped = CheckSession::default();
    scoped
        .verify(siblings(false, false), VerifyOptions::default())
        .unwrap();
    scoped.verify(scope, VerifyOptions::default()).unwrap();
    assert_eq!(scoped.reused_headers(), 2);
    old.marks[6].1 += 1;
    assert!(!plan(old, &next));
    old.marks[6].1 -= 1;

    let mut changed = next;
    let ItemKind::Def(_, value) = &mut changed.items[2].kind else {
        unreachable!()
    };
    *value = E::Var("True".into()).into();
    let cold = verify(changed.clone()).unwrap_err();
    let warm = session
        .verify(changed, VerifyOptions::default())
        .unwrap_err();
    assert_eq!(diagnostics(cold), diagnostics(warm));
    assert_eq!(session.reused_headers(), 0);
}

#[test]
fn reordered_forward_reads_are_rechecked_even_without_linker_edges() {
    let mut db = Database::default();
    let ws = Workspace::new(&db, BTreeMap::new());
    ws.put(&mut db, "/A.nk".into(), "a = 1\n{ a }".into(), vec![]);
    ws.put(
        &mut db,
        "/B.nk".into(),
        "!{ A = \"A.nk\" }\nb = A.a\n{ b }".into(),
        vec![],
    );
    let root = ws.put(
        &mut db,
        "/main.nk".into(),
        "!{ B = \"B.nk\" }\nmain = B.b".into(),
        vec![],
    );
    let mut p = link(&db, ws, root).program.clone().unwrap();
    p.dictionary_imports.clear();
    let mut session = CheckSession::default();
    session.verify(p.clone(), VerifyOptions::default()).unwrap();
    p.items.swap(0, 1);
    let cold = verify(p.clone()).unwrap_err();
    let warm = session.verify(p, VerifyOptions::default()).unwrap_err();
    assert_eq!(diagnostics(cold), diagnostics(warm));
    assert_eq!(session.reused_headers(), 0);
}

fn assert_same(a: &Verified, b: &Verified, clean: &CheckSession, warm: &CheckSession) {
    kernel::assert_executable(&a.core, &b.core);
    assert_eq!(a.types, b.types);
    assert_checkpoint(clean, warm);
}

fn assert_checkpoint(clean: &CheckSession, warm: &CheckSession) {
    let a = clean.last.as_ref().unwrap();
    let b = warm.last.as_ref().unwrap();
    assert_eq!(a.marks, b.marks);
    assert_eq!(a.binders, b.binders);
    assert_eq!(a.origins, b.origins);
    assert_eq!(a.proofs, b.proofs);
    assert_eq!(a.state.entry, b.state.entry);
    assert!(a.state.signatures == b.state.signatures);
    assert_eq!(a.globals.len(), b.globals.len());
    for name in a.globals.keys() {
        assert!(a.globals[name].ty == b.globals[name].ty, "type of {name}");
        assert_eq!(a.globals[name].span, b.globals[name].span, "span of {name}");
        assert!(
            Bodies::new(&a.state).get(name) == Bodies::new(&b.state).get(name),
            "body of {name}"
        );
    }
}

// Use the same project loader as the demand probes, but exercise the public
// production session rather than the experimental dirty-read tracker.
#[test]
#[ignore = "set CENSUS_SERIES to a path list of successful clients and optionally CENSUS_LIBRARY=NAME=DIR"]
fn production_series() -> anyhow::Result<()> {
    let paths = std::env::var_os("CENSUS_SERIES")
        .ok_or_else(|| anyhow::anyhow!("missing CENSUS_SERIES"))?;
    let mut warm = CheckSession::default();
    let mut checks = CheckSession::default();
    for path in std::env::split_paths(&paths) {
        let (db, ws, root) = kernel::load_entry(&path, |_| {})?;
        let bundle = link(&db, ws, root);
        let p = bundle.program.clone()?;
        let mut clean = CheckSession::default();
        // Run the original eager substitution traversal in the clean
        // session so identical mistakes in both fast paths cannot agree.
        let a = naktam_kernel::testing::without_reuse(|| {
            naktam_kernel::testing::with_copying_substitution(|| {
                clean.verify(p.clone(), VerifyOptions::default())
            })
        })?;
        check_using(&p, VerifyOptions::default(), Some(&mut checks))?;
        let b = warm.verify(p, VerifyOptions::default())?;
        assert_checkpoint(&clean, &checks);
        assert_eq!(checks.reused_headers(), warm.reused_headers());
        assert_eq!(checks.reinstated_headers(), warm.reinstated_headers());
        eprintln!(
            "{}: reused {} proposals, {} kernel headers",
            path.display(),
            warm.reused_headers(),
            warm.reinstated_headers()
        );
        assert_same(&a, &b, &clean, &warm);
        let checkpoint = warm.last.as_ref().unwrap();
        let submission = Checker::submission_from(
            &checkpoint.source,
            &checkpoint.state,
            checkpoint.globals.iter(),
        );
        let direct = naktam_kernel::testing::with_call_local(|| {
            PRELUDE.with(Checker::kernel).recheck(&submission).unwrap()
        });
        kernel::assert_executable(&direct, &b.core);
    }
    Ok(())
}

#[test]
fn solved_aliases_and_nested_endpoint_edits_match_clean_replay() {
    let mut warm = CheckSession::default();
    for (delta, valid) in [(0, true), (1, false), (0, true)] {
        let p = bundled(&format!(
            r#"
identity : @{{a : Type}} -> a -> a
identity = x => x
apply : (Nat -> Nat) -> Nat -> Nat
apply = f => n => f n
next : Nat -> Nat
next = apply (n => n + 1)
step : (n : Nat) -> next n === n + 1
step = n => Refl
alias : (n : Nat) -> apply (k => k + 1) n === n + 1
alias = step
example : next (identity 2) === 3 + {delta}
example = step (identity 2)
"#
        ))
        .unwrap();
        let mut cold = CheckSession::default();
        let a = cold.verify(p.clone(), VerifyOptions::default());
        let b = warm.verify(p, VerifyOptions::default());
        if valid {
            assert_same(&a.unwrap(), &b.unwrap(), &cold, &warm);
        } else {
            assert!(warm.reused_headers() >= 10);
            assert_eq!(diagnostics(a.unwrap_err()), diagnostics(b.unwrap_err()));
        }
    }
}

fn overlap(side: &str, base: u32, goal: u32) -> Program {
    let mut db = Database::default();
    let ws = Workspace::new(&db, BTreeMap::new());
    let mut add = |name: &str, src: String| ws.put(&mut db, format!("/{name}.nk"), src, vec![]);
    add("Base", format!("value : Nat\nvalue = {base}\n{{ value }}"));
    add(
        "User",
        "!{ B = \"Base.nk\" }\ntwice = B.value + B.value\n{ twice }".into(),
    );
    add("Lib", "Tag ::= { Mark : Nat -> Tag; }\ninstance : Tag\ninstance = Mark 4\nget : ?{d : Tag} -> Nat -> Tag\nget = n => d\n{ Tag, Mark, get, instance }".into());
    add(
        "Use",
        "!{ L = \"Lib.nk\" }\nx : L.Tag\nx = L.get 1\n{ x }".into(),
    );
    add("Side", "id = (n : Nat) => n\n{ id }".into());
    let root = add(
        "main",
        format!(
            "!{{ {side} B = \"Base.nk\", L = \"Lib.nk\", U = \"User.nk\", T = \"Use.nk\" }}\nproof : U.twice === {goal}\nproof = Refl\nmain = T.x"
        ),
    );
    link(&db, ws, root).program.clone().unwrap()
}

#[test]
fn overlapping_graphs_rejoin_independent_imports_and_relocate_editor_links() {
    let mut check = CheckSession::default();
    let mut editor = CheckSession::default();
    let side = "S = \"Side.nk\",";
    for (prefix, value, goal, hits) in [
        ("", 1, 2, 0),
        (side, 1, 2, 10),
        ("", 2, 4, 7),
        (side, 3, 4, 7),
        (side, 2, 4, 10),
    ] {
        let p = overlap(prefix, value, goal);
        let mut cold = CheckSession::default();
        let a = cold.verify(p.clone(), VerifyOptions::default());
        let b = check.verify(p.clone(), VerifyOptions::default());
        if goal == value * 2 {
            assert_same(&a.unwrap(), &b.unwrap(), &cold, &check);
        } else {
            assert_eq!(diagnostics(a.unwrap_err()), diagnostics(b.unwrap_err()));
        }
        assert_eq!(editor.analyze(&p), analyze(&p));
        assert_eq!(check.reused_headers(), hits);
        assert_eq!(editor.reused_headers(), hits);
    }
}

#[test]
fn an_absent_dictionary_becoming_visible_invalidates_an_unchanged_consumer() {
    let program = |insert: bool| {
        let mut db = Database::default();
        let ws = Workspace::new(&db, BTreeMap::new());
        let mut add =
            |name: &str, src: &str| ws.put(&mut db, format!("/{name}.nk"), src.into(), vec![]);
        add(
            "Lib",
            "Tag ::= { Mark : Nat -> Tag; }\none : Tag\none = Mark 1\nget : ?{d : Tag} -> Nat -> Tag\nget = n => d\n{ Tag, Mark, get, one }",
        );
        add(
            "New",
            "!{ L = \"Lib.nk\" }\ntwo : L.Tag\ntwo = L.Mark 2\n{ two }",
        );
        add("Use", "!{ L = \"Lib.nk\" }\nx = L.get 1\n{ x }");
        add("Side", "z = 0\n{ z }");
        let extra = if insert { "N = \"New.nk\"," } else { "" };
        let root = add(
            "main",
            &format!("!{{ L = \"Lib.nk\", {extra} S = \"Side.nk\", U = \"Use.nk\" }}\nmain = U.x"),
        );
        link(&db, ws, root).program.clone().unwrap()
    };
    let added = program(true);
    let name = |s: &str| {
        added
            .items
            .iter()
            .find_map(|i| match &i.kind {
                ItemKind::Def(n, _) if n.ends_with(s) => Some(n.clone()),
                _ => None,
            })
            .unwrap()
    };
    let scope = dictionary::namespace(&name(".x")).to_string();
    let mut warm = CheckSession::default();
    let mut editor = CheckSession::default();
    // Give both programs the very same visibility set, even when there
    // isn't yet a binding at that name. Checking just the set is unsound.
    for insert in [false, true, false] {
        let mut p = program(insert);
        p.dictionary_imports
            .entry(scope.clone())
            .or_default()
            .insert(name(".two"));
        assert_eq!(editor.analyze(&p), analyze(&p));
        let clean = verify(p.clone());
        let result = warm.verify(p, VerifyOptions::default());
        if insert {
            assert_eq!(
                diagnostics(clean.unwrap_err()),
                diagnostics(result.unwrap_err())
            );
            assert!(warm.reused_headers() >= 6);
        } else {
            kernel::assert_executable(&clean.unwrap().core, &result.unwrap().core);
        }
    }
}

#[test]
fn changed_generated_eliminator_invalidates_consumers_but_not_other_imports() {
    let mut db = Database::default();
    let ws = Workspace::new(&db, BTreeMap::new());
    let family = ws.put(&mut db, "/F.nk".into(), String::new(), vec![]);
    ws.put(
        &mut db,
        "/Side.nk".into(),
        "side = 1\n{ side }".into(),
        vec![],
    );
    ws.put(
        &mut db,
        "/User.nk".into(),
        "!{ F = \"F.nk\" }\nread : F.Box -> Nat\nread = \\{ F.Pack x => x; }\n{ read }".into(),
        vec![],
    );
    let root = ws.put(
        &mut db,
        "/main.nk".into(),
        "!{ F = \"F.nk\", S = \"Side.nk\", U = \"User.nk\" }\nmain = S.side".into(),
        vec![],
    );
    let mut warm = CheckSession::default();
    let mut editor = CheckSession::default();
    for (field, valid) in [("Nat", true), ("Bool", false), ("Nat", true)] {
        family.edit(
            &mut db,
            format!("Box ::= {{ Pack : {field} -> Box; }}\n{{ Box, Pack }}"),
        );
        let p = link(&db, ws, root).program.clone().unwrap();
        assert_eq!(analyze(&p), editor.analyze(&p));
        let cold = verify(p.clone());
        let result = warm.verify(p, VerifyOptions::default());
        if valid {
            kernel::assert_executable(&cold.unwrap().core, &result.unwrap().core);
        } else {
            assert_eq!(
                diagnostics(cold.unwrap_err()),
                diagnostics(result.unwrap_err())
            );
            assert_eq!(warm.reused_headers(), 1);
            assert_eq!(editor.reused_headers(), 1);
        }
    }
}

#[test]
fn entry_binder_edits_preserve_replay_of_imports_and_regenerate_fold_ids() {
    let mut db = Database::default();
    let ws = Workspace::new(&db, BTreeMap::new());
    ws.put(&mut db, "/Lib.nk".into(),
        "Box ::= { Pack : Nat -> Box; }\nread : Box -> Nat\nread = \\{ Pack n => n; }\nlemma : read (Pack 1) === 1\nlemma = Refl\n{ Box, Pack, read }".into(), vec![]);
    let root = ws.put(&mut db, "/main.nk".into(), String::new(), vec![]);
    let mut session = CheckSession::default();
    for (i, body) in [
        "1",
        "{ a = 1; a }",
        "{ a = 1; b = a; b }",
        "1",
        "{ a = 1; a }",
    ]
    .iter()
    .enumerate()
    {
        root.edit(
            &mut db,
            format!("!{{ L = \"Lib.nk\" }}\nmain = L.read (L.Pack {body})"),
        );
        let p = link(&db, ws, root).program.clone().unwrap();
        let cold = verify(p.clone()).unwrap();
        let warm = session.verify(p, VerifyOptions::default()).unwrap();
        // Includes the actual fold adapter's IDs, not just alpha equivalence.
        kernel::assert_executable(&cold.core, &warm.core);
        assert_eq!(
            session.reinstated_headers(),
            if i == 0 { 0 } else { 4 },
            "edit {i}"
        );
    }
}

#[test]
fn editor_replays_but_only_execution_materializes() {
    let p = bundled("x : Nat\nx = 1\nmain = x").unwrap();
    let mut session = CheckSession::default();
    let (verified, full) = timings::capture(|| session.verify(p.clone(), VerifyOptions::default()));
    verified.unwrap();
    assert!(full.iter().any(|s| s.phase == "materialize"));
    let (analysis, editor) = timings::capture(|| session.analyze(&p));
    assert!(analysis.errors.is_empty());
    assert!(editor.iter().any(|s| s.phase == timings::EXPORT));
    assert_eq!(
        editor
            .iter()
            .filter(|s| s.phase == timings::REPLAY && s.header.is_some())
            .count(),
        p.items.len()
    );
    assert!(!editor.iter().any(|s| s.phase == "materialize"));
}

#[test]
fn validation_and_execution_share_only_successful_checkpoints() {
    let mut session = CheckSession::default();
    let p = overlap("", 1, 2);
    let options = VerifyOptions::default();
    let (ok, phases) = timings::capture(|| check_using(&p, options, Some(&mut session)));
    ok.unwrap();
    assert!(!phases.iter().any(|s| s.phase == "materialize"));
    let bad = overlap("", 1, 3);
    let error = verify(bad.clone()).unwrap_err();
    assert_eq!(
        diagnostics(check_using(&bad, options, Some(&mut session)).unwrap_err()),
        diagnostics(error)
    );
    let full = session.verify(p.clone(), options).unwrap();
    assert_eq!(session.reused_headers(), p.items.len());
    assert!(session.reinstated_headers() > 0);
    kernel::assert_executable(&verify(p.clone()).unwrap().core, &full.core);
    check_using(&p, options, Some(&mut session)).unwrap();
    assert!(session.reinstated_headers() > 0);
    assert_eq!(session.reused_headers(), p.items.len());
}
