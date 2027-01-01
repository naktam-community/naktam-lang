//! Developer probe only. Always elaborate and replay the entire linked program
//! *before* asking about reachability. This graph cannot authorize pruning.
use super::*;
use naktam_kernel::testing::{Sample, observe};
use std::time::Duration;

#[derive(Default)]
struct Row {
    signed_proof: bool,
    nodes: usize,
    refs: BTreeSet<String>,
    unfolded: BTreeSet<String>,
    candidates: BTreeSet<String>,
    elab: Duration,
    replay: Duration,
}

type Graph = BTreeMap<String, Row>;

impl Row {
    fn scan(&mut self, t: &Term) {
        self.nodes += 1;
        if let Const(n) = t {
            self.refs.insert(n.clone());
        }
        t.children(|x| self.scan(x));
    }

    fn record(&mut self, elab: Sample, replay: Sample) {
        self.elab += elab.elapsed;
        self.replay += replay.elapsed;
        self.unfolded.extend(elab.unfolded);
        self.unfolded.extend(replay.unfolded);
        self.candidates.extend(elab.candidates);
    }
}

fn measure(p: &Program) -> anyhow::Result<Graph> {
    let (mut s, kernel) = PRELUDE.with(|base| (base.prelude_context(), base.kernel()));
    s.builtin = false;
    let ((), elab) = observe(|| s.elaborate(p));
    if !s.report.errors.is_empty() {
        return Err(diagnostics::Errors(s.report.errors).into());
    }
    let submission = s.submission(p);
    let (checked, replay) = observe(|| kernel.recheck(&submission));
    drop(checked?);
    assert_eq!(elab.len(), p.items.len());
    assert_eq!(replay.len(), p.items.len());

    // Count each family once, including its constructors, generated eliminators
    // and fold adapter. A reference to any member reaches the entire group.
    let mut graph = Graph::new();
    let mut owners = BTreeMap::new();
    for ((item, e), r) in p.items.iter().zip(elab).zip(replay) {
        let name = match &item.kind {
            ItemKind::Def(n, _) | ItemKind::Signature(n, _) | ItemKind::Data(n, ..) => n,
        };
        let row = graph.entry(name.clone()).or_default();
        row.record(e, r);
        // The definition's type is already the declared signature when signed.
        if matches!(item.kind, ItemKind::Signature(..)) {
            continue;
        }
        row.signed_proof = s.proof_signatures.contains(name);
        let mut members = vec![name.clone()];
        if let ItemKind::Data(_, _, ctors) = &item.kind {
            members.extend(ctors.iter().map(|(c, _)| c.clone()));
            members.extend(
                Elimination::ALL
                    .map(|k| k.name(name))
                    .into_iter()
                    .filter(|k| s.recursors.contains_key(k)),
            );
        }
        for member in members {
            row.scan(&s.globals[&member].ty);
            if let Some(body) = s.defs.get(&member) {
                row.scan(body);
            }
            owners.insert(member, name.clone());
        }
        if name == "main"
            && let Some(entry) = &s.entry
        {
            row.scan(entry);
        }
    }
    for row in graph.values_mut() {
        for names in [&mut row.refs, &mut row.unfolded, &mut row.candidates] {
            *names = names
                .iter()
                .filter_map(|n| owners.get(n).cloned())
                .collect();
        }
    }
    Ok(graph)
}

fn reachable<'a>(graph: &'a Graph, target: &'a str, observed: bool) -> BTreeSet<&'a str> {
    let mut pending = vec![target];
    let mut seen = BTreeSet::new();
    while let Some(n) = pending.pop() {
        if seen.insert(n) {
            let row = &graph[n];
            pending.extend(row.refs.iter().map(String::as_str));
            if observed {
                pending.extend(
                    row.unfolded
                        .iter()
                        .chain(&row.candidates)
                        .map(String::as_str),
                );
            }
        }
    }
    seen
}

fn report(graph: &Graph, target: &str) -> anyhow::Result<()> {
    let target = if graph.contains_key(target) {
        target
    } else {
        graph
            .keys()
            .find(|n| naktam_core::surface_name(n) == target)
            .ok_or_else(|| anyhow::anyhow!("no linked declaration `{target}`"))?
    };
    let core = reachable(graph, target, false);
    let observed = reachable(graph, target, true);
    let unfolded: BTreeSet<_> = graph.values().flat_map(|row| &row.unfolded).collect();
    let candidates: BTreeSet<_> = graph.values().flat_map(|row| &row.candidates).collect();
    let proofs_unfolded = unfolded.iter().filter(|n| graph[**n].signed_proof).count();
    eprintln!(
        "target={target} core={} observed={} unfolded={} proofs_unfolded={proofs_unfolded} candidates={}",
        core.len(),
        observed.len(),
        unfolded.len(),
        candidates.len()
    );
    eprintln!(
        "group declarations signed_proofs nodes node_bytes elab_us replay_us proof_elab_us proof_replay_us"
    );
    for (group, inside) in [
        ("all", None),
        ("inside", Some(true)),
        ("outside", Some(false)),
    ] {
        let rows: Vec<_> = graph
            .iter()
            .filter(|(name, _)| inside.is_none_or(|b| b == observed.contains(name.as_str())))
            .map(|(_, row)| row)
            .collect();
        let proofs: Vec<_> = rows.iter().copied().filter(|r| r.signed_proof).collect();
        let us = |rows: &[&Row], stage: fn(&Row) -> Duration| {
            rows.iter().map(|r| stage(r)).sum::<Duration>().as_micros()
        };
        let nodes: usize = rows.iter().map(|r| r.nodes).sum();
        eprintln!(
            "{group} {} {} {nodes} {} {} {} {} {}",
            rows.len(),
            proofs.len(),
            nodes * size_of::<Term>(),
            us(&rows, |r| r.elab),
            us(&rows, |r| r.replay),
            us(&proofs, |r| r.elab),
            us(&proofs, |r| r.replay)
        );
    }
    let mut outside: Vec<_> = graph
        .iter()
        .filter(|(n, _)| !observed.contains(n.as_str()))
        .collect();
    outside.sort_by_key(|(_, r)| std::cmp::Reverse(r.elab + r.replay));
    for (name, row) in outside.into_iter().take(5) {
        eprintln!("outside_us {} {name}", (row.elab + row.replay).as_micros());
    }
    Ok(())
}

pub(super) fn loaded_project(
    edit: impl FnOnce(&mut String),
) -> anyhow::Result<(naktam_db::Database, naktam_db::Workspace, naktam_db::Source)> {
    load_entry(std::path::Path::new(&std::env::var("CENSUS_FILE")?), edit)
}

pub(crate) fn load_entry(
    entry: &std::path::Path,
    edit: impl FnOnce(&mut String),
) -> anyhow::Result<(naktam_db::Database, naktam_db::Workspace, naktam_db::Source)> {
    use naktam_db::{
        Database, Libraries, Workspace,
        lock::{
            self,
            external::{self, Bindings},
        },
        packages,
    };
    use std::path::Path;
    let path = entry.canonicalize()?;
    let file = path
        .to_str()
        .ok_or_else(|| anyhow::anyhow!("entry path must be UTF-8"))?;
    let mut libraries = Libraries::default();
    if let Ok(spec) = std::env::var("CENSUS_LIBRARY") {
        let (name, root) = spec
            .split_once('=')
            .ok_or_else(|| anyhow::anyhow!("expected CENSUS_LIBRARY=NAME=DIR"))?;
        libraries.add(name, Path::new(root))?;
    }
    if let Some(root) = packages::discover(path.parent().unwrap())? {
        packages::resolve(&root, &mut libraries, None)?;
    }
    let mut db = Database::default();
    let ws = Workspace::with_libraries(&mut db, libraries);
    let mut source = std::fs::read_to_string(&path)?;
    edit(&mut source);
    let root = ws.put(&mut db, file.into(), source, vec![]);
    let imports = ws.load(&mut db, file, &Default::default());
    let (inputs, _) = external::bind(
        &path,
        &imports,
        lock::read_project(&path)?,
        Bindings::Symbolic,
    )?;
    root.update_inputs(&mut db, &inputs);
    Ok((db, ws, root))
}

pub(super) fn linked_project(edit: impl FnOnce(&mut String)) -> anyhow::Result<Program> {
    let (db, ws, root) = loaded_project(edit)?;
    let bundle = naktam_db::link(&db, ws, root);
    let program = bundle
        .program
        .as_ref()
        .map_err(|d| anyhow::anyhow!("{}", bundle.render(d)))?;
    eprintln!(
        "files={} headers={}",
        bundle.files.len(),
        program.items.len()
    );
    Ok(program.clone())
}

#[test]
#[ignore = "set CENSUS_FILE and CENSUS_TARGET; see docs/DEMAND.md"]
fn project() -> anyhow::Result<()> {
    report(
        &measure(&linked_project(|_| {})?)?,
        &std::env::var("CENSUS_TARGET")?,
    )
}

#[test]
fn references_include_types_evidence_and_generated_members() {
    let src = r#"
Thing ::= { First : Thing; Second : Thing; }
Alias = Nat
choose : Thing -> Alias
choose = \{ First => 1; Second => 2; }
lemma : choose First === 1
lemma = Refl
unused : 2 === 2
unused = Refl
target : 1 === 1
target = lemma
main = 4
"#;
    let graph = measure(&bundled(src).unwrap()).unwrap();
    assert_eq!(graph.len(), 7);
    assert_eq!(
        reachable(&graph, "target", false),
        BTreeSet::from(["Alias", "Thing", "choose", "lemma", "target"])
    );
    assert!(graph["unused"].signed_proof);
    assert!(graph["lemma"].unfolded.contains("choose"));
    assert_eq!(reachable(&graph, "main", true), BTreeSet::from(["main"]));
    let bad = bundled(&src.replace("2 === 2", "2 === 3")).unwrap();
    assert!(measure(&bad).is_err());
}

#[test]
fn implicit_dictionary_is_a_core_dependency() {
    let p = bundled(
        r#"
Equal : Type -> Type
Equal = a => { equal : a -> a -> Bool }
same : @{a : Type} -> ?{eq : Equal a} -> a -> a -> Bool
same = x => y => eq.equal x y
nat : Equal Nat
nat = { equal = x => y => x == y }
other : Equal Bool
other = { equal = x => y => True }
main = same 1 2
"#,
    )
    .unwrap();
    let graph = measure(&p).unwrap();
    assert!(graph["main"].candidates.contains("nat"));
    assert!(reachable(&graph, "main", false).contains("nat"));
    // A rejected candidate isn't in the proposed term. Counting only that
    // term would miss part of the work of establishing uniqueness.
    assert!(!reachable(&graph, "main", false).contains("other"));
    assert!(reachable(&graph, "main", true).contains("other"));
}

#[test]
fn private_imported_proofs_are_checked_but_not_roots() {
    use naktam_db::{Database, Workspace, link};
    let mut db = Database::default();
    let ws = Workspace::new(&db, BTreeMap::new());
    let src = ws.put(
        &mut db,
        "main.nk".into(),
        "!{ M = \"M.nk\" }\nmain = M.answer".into(),
        vec![],
    );
    let library = "private : 1 === 1\nprivate = Refl\nanswer = 4\n{ answer }";
    let dep = ws.put(&mut db, "M.nk".into(), library.into(), vec![]);
    let graph = measure(link(&db, ws, src).program.as_ref().unwrap()).unwrap();
    assert_eq!(graph.len(), 3);
    assert_eq!(
        reachable(&graph, "main", true),
        BTreeSet::from(["main", "M.answer"])
    );
    assert!(graph["M.private"].signed_proof);
    assert!(report(&graph, "missing").is_err());
    dep.edit(&mut db, library.replace("1 === 1", "1 === 2"));
    let error = measure(link(&db, ws, src).program.as_ref().unwrap())
        .err()
        .unwrap();
    assert!(
        error.to_string().contains("cannot establish evidence"),
        "{error}"
    );
}
