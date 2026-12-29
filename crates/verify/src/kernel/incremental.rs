//! A single in-memory elaboration checkpoint, never an authority for replay.
//! Do not use the census as an invalidation key: it cannot describe absence.
use super::*;
use naktam_kernel::{
    Executable,
    testing::{HeaderReads, header_reads, observe},
};
use std::time::Instant;
mod demand;
mod rebase;
mod relocate;
mod tests;
use rebase::Rebase;

// Keep the last successful linked source and proposal, not a solver, executable
// or a copy of the whole environment per declaration.
struct Snapshot {
    source: Program,
    displays: BTreeMap<String, String>,
    marks: Vec<(Id, usize)>,
    reads: Vec<HeaderReads>,
    registrations: BTreeMap<String, String>,
    list_origins: [BTreeMap<String, usize>; 2],
    globals: global_reads::Globals,
    state: State,
    proofs: BTreeSet<String>,
    binders: BTreeMap<Id, Option<Span>>,
    simplified_lists: BTreeMap<String, Term>,
}

#[derive(Default)]
struct Changed {
    bodies: BTreeSet<String>,
    types: BTreeSet<String>,
    layouts: BTreeSet<String>,
}

impl Snapshot {
    fn compatible(&self, next: &Program) -> bool {
        let prev = &self.source;
        prev.keys == next.keys && prev.stores == next.stores
    }

    fn matching(
        &self,
        next: &Program,
        start: usize,
        same_imports: bool,
        changed: &Changed,
    ) -> (Vec<isize>, usize) {
        let mut examined = 0;
        let shifts = self.source.items[start..]
            .iter()
            .zip(&next.items[start..])
            .zip(&self.reads[start..])
            .zip(&self.globals.reads[start..])
            .map_while(|(((a, b), reads), types)| {
                examined += 1;
                if !reads.bodies.is_disjoint(&changed.bodies)
                    || !reads.layouts.is_disjoint(&changed.layouts)
                    || types.intersects(&changed.types)
                {
                    return None;
                }
                // Scope::enter selects exactly one namespace. All imports
                // there matter, including names absent from the old term.
                if !same_imports {
                    let (ItemKind::Def(n, _) | ItemKind::Signature(n, _) | ItemKind::Data(n, ..)) =
                        &b.kind;
                    let ns = dictionary::namespace(n);
                    if self.source.dictionary_imports.get(ns) != next.dictionary_imports.get(ns) {
                        return None;
                    }
                }
                relocate::offset(a, b)
            })
            .collect();
        (shifts, examined)
    }

    fn restore(
        &self,
        s: &mut Checker,
        p: &Program,
        start: usize,
        shifts: &[isize],
        ids: &Rebase,
    ) -> Option<()> {
        let range = start..start + shifts.len();
        s.globals
            .reads
            .extend_from_slice(&self.globals.reads[range.clone()]);
        if self.cache_count(range.end) != self.cache_count(start) {
            // Installing a later literal early can change what fits the
            // reduction budget. Only expose keys warmed by this exact range.
            let lists = self.state.text_lists.borrow();
            let source = [&*lists, &self.simplified_lists];
            let target = [
                s.state.text_lists.get_mut(),
                s.simplified_text_lists.get_mut(),
            ];
            for (mode, cache) in target.into_iter().enumerate() {
                for (key, &i) in &self.list_origins[mode] {
                    if range.contains(&i) {
                        cache.insert(key.clone(), source[mode][key].clone());
                        s.list_origins[mode].insert(key.clone(), i);
                    }
                }
            }
        }
        // Only recreate entries visible at this point, in original order.
        // Never let a later definition leak back across its signature.
        for (i, &shift) in range.zip(shifts) {
            let item = &p.items[i];
            let start = if i == 0 {
                s.fresh.get()
            } else {
                self.marks[i - 1].0
            };
            let (end, lists) = self.marks[i];
            for (&id, span) in self.binders.range((
                std::ops::Bound::Excluded(start),
                std::ops::Bound::Included(end),
            )) {
                let mut span = span.clone();
                if let Some(s) = &mut span {
                    relocate::shift(s, shift)?;
                }
                s.dictionaries.binders.insert(ids.id(id)?, span);
            }
            let end = ids.cursor(end)?;
            s.fresh.set(end);
            s.header_marks.as_mut().unwrap().push((end, lists));
            s.dictionaries.enter(item, p);
            match &item.kind {
                ItemKind::Signature(name, _) => {
                    s.signatures
                        .insert(name.clone(), ids.term(&self.state.signatures[name])?);
                    if self.proofs.contains(name) {
                        s.proof_signatures.insert(name.clone());
                    }
                }
                ItemKind::Def(name, _) => {
                    self.install(s, name, Some(item.name_span.clone()), ids)?;
                    if let Some(ty) = s.state.signatures.get(name) {
                        s.dictionaries
                            .register(&s.globals[name], ty, Bodies::new(&s.state), false);
                    }
                    if name == "main"
                        && let Some(entry) = &self.state.entry
                    {
                        s.entry = Some(ids.term(entry)?);
                    }
                }
                ItemKind::Data(name, params, ctors) => {
                    if !s.families.contains_key(name) {
                        s.dictionaries.inductives.insert(name.clone(), params.len());
                    }
                    self.install(s, name, Some(item.name_span.clone()), ids)?;
                    s.families
                        .insert(name.clone(), self.state.families[name].clone());
                    for (ctor, ty) in ctors {
                        self.install(s, ctor, ty.binding.clone(), ids)?;
                        s.constructors
                            .insert(ctor.clone(), self.state.constructors[ctor].clone());
                    }
                    for kind in Elimination::ALL {
                        let k = kind.name(name);
                        if let Some(layout) = self.state.recursors.get(&k)
                            && !s.recursors.contains_key(&k)
                        {
                            self.install(s, &k, Some(item.name_span.clone()), ids)?;
                            s.recursors.insert(k, layout.clone());
                        }
                    }
                }
            }
        }
        Some(())
    }

    fn cache_count(&self, before: usize) -> usize {
        self.marks[..before].last().map_or(0, |m| m.1)
    }

    // The earlier context may differ only at tracked names. Compare before
    // erasure: a different proof is a real body change too. On failure check
    // the whole suffix without using the translation or dirty set again.
    fn bridge(
        &self,
        s: &Checker,
        i: usize,
        start: Id,
        ids: &mut Rebase,
        changed: &mut Changed,
    ) -> Option<()> {
        let (old, lists) = self.marks[i];
        let (new, current) = s.header_marks.as_ref().unwrap()[i];
        // Counts alone don't identify a newly populated cache.
        if !s.report.errors.is_empty() || lists != current {
            return None;
        }
        if lists != self.cache_count(i) {
            let old_lists = self.state.text_lists.borrow();
            let prior = [&*old_lists, &self.simplified_lists];
            let now = [s.text_lists.borrow(), s.simplified_text_lists.borrow()];
            for (mode, origins) in s.list_origins.iter().enumerate() {
                for (key, &first) in origins {
                    if first != i {
                        continue;
                    }
                    if self.list_origins[mode].get(key) != Some(&i) {
                        return None;
                    }
                    // A cached alias can change even when its definition
                    // didn't. Every hit passes through transparent_body,
                    // so invalidate readers of this key in either mode.
                    if prior[mode][key] != now[mode][key] {
                        changed.bodies.insert(key.clone());
                    }
                }
            }
        }
        let mut terms = vec![];
        let mut tracked_types = BTreeMap::new();
        let mut body = None;
        match &self.source.items[i].kind {
            ItemKind::Signature(name, _) => {
                if self.proofs.contains(name) != s.proof_signatures.contains(name) {
                    return None;
                }
                terms.push((&self.state.signatures[name], &s.signatures[name]));
            }
            ItemKind::Def(name, _) => {
                if self.registrations.get(name) != s.dictionaries.registrations.get(name)
                    || (name == "main" && self.state.entry != s.entry)
                {
                    return None;
                }
                // Only signed definitions can register implicit candidates.
                // An inferred type is consumed through global lookups, even
                // if an alias's body stays byte-for-byte unchanged.
                if name != "main" && !s.signatures.contains_key(name) {
                    tracked_types.insert(terms.len(), name.clone());
                }
                terms.push((&self.globals[name].ty, &s.globals[name].ty));
                body = Some(name);
            }
            ItemKind::Data(name, _, _) => {
                let before = self.state.families.get(name)?;
                let after = s.families.get(name)?;
                if before.len() != after.len() {
                    return None;
                }
                // Only one name can differ, at a fixed branch position.
                // Never rewrite a reference in a cached term. Readers of the
                // old key, misses at the new key and branch users all rerun.
                let mut rename = None;
                terms.push((&self.globals[name].ty, &s.globals[name].ty));
                for (j, (a, b)) in before.iter().zip(after).enumerate() {
                    if self.state.constructors[a] != s.constructors[b] {
                        return None;
                    }
                    if a != b {
                        if rename.replace((j, b)).is_some() {
                            return None;
                        }
                        changed.types.extend([a.clone(), b.clone()]);
                        changed.layouts.extend([name.clone(), a.clone(), b.clone()]);
                    }
                    tracked_types.insert(terms.len(), a.clone());
                    terms.push((&self.globals[a].ty, &s.globals[b].ty));
                }
                for kind in Elimination::ALL {
                    let k = kind.name(name);
                    let prev = self.state.recursors.get(&k);
                    let next = s.recursors.get(&k);
                    if let (Some((j, b)), Some(layout)) = (rename, prev) {
                        let mut expected = layout.clone();
                        expected.branches.get_mut(j)?.0 = b.clone();
                        if Some(&expected) != next {
                            return None;
                        }
                        changed.layouts.insert(k.clone());
                    } else if prev != next {
                        return None;
                    }
                    if next.is_some() {
                        tracked_types.insert(terms.len(), k.clone());
                        terms.push((&self.globals[&k].ty, &s.globals[&k].ty));
                        if kind == Elimination::Fold {
                            terms.push((self.state.defs.get(&k)?, s.defs.get(&k)?));
                        }
                    }
                }
            }
        }
        let interface_len = terms.len();
        if let Some(name) = body {
            terms.push((&self.state.defs[name], &s.defs[name]));
        }
        let new_start = ids.cursor(start)?;
        // An edit can add private binders. If they cannot be paired, map
        // only the interface and force every body reader to run again. No
        // non-reader can have copied a private binder out of that body.
        let interface_only = ids.extend(start, old, new, &terms).is_none();
        if interface_only {
            body?;
            ids.extend(start, old, new, &terms[..interface_len])?;
        }
        for (index, &(a, b)) in terms[..interface_len].iter().enumerate() {
            if ids.term(a)? != *b {
                // Only tracked global types may differ. Signed types, family
                // signatures and fold adapter bodies must still agree.
                changed.types.insert(tracked_types.remove(&index)?);
            }
        }
        let keys = |start, end| {
            (
                std::ops::Bound::Excluded(start),
                std::ops::Bound::Included(end),
            )
        };
        let mut current = s.dictionaries.binders.range(keys(new_start, new));
        for (&id, _) in self.binders.range(keys(start, old)) {
            if ids.id(id)? != *current.next()?.0 {
                return None;
            }
        }
        if current.next().is_some() {
            return None;
        }
        if let Some(name) = body
            && (interface_only || ids.term(&self.state.defs[name])? != s.defs[name])
        {
            changed.bodies.insert(name.clone());
        }
        Some(())
    }

    fn install(&self, s: &mut Checker, name: &str, span: Option<Span>, ids: &Rebase) -> Option<()> {
        let b = &self.globals[name];
        s.global(name, ids.term(&b.ty)?, span);
        if let Some(body) = self.state.defs.get(name) {
            s.defs.insert(name.into(), ids.term(body)?);
        }
        Some(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reuse {
    Prefix,
    Equal,
    Reads,
}

#[derive(Default)]
struct Session(Option<Snapshot>);

struct Run {
    prefix: usize,
    reused: usize,
    // Individually re-elaborated headers, excluding any fallback suffix.
    rechecked: Vec<usize>,
    examined: usize,
    rebase: rebase::Stats,
    suffix: usize,
    replayed: usize,
    types: BTreeMap<String, String>,
    result: std::result::Result<Executable, Vec<Diagnostic>>,
}

// Only the prelude seeds replay, including when the proposal is borrowed
// directly from the checkpoint. A failed replay may stop at any header.
fn replay(proposal: naktam_kernel::Submission<'_>) -> (Result<Executable>, usize) {
    let kernel = PRELUDE.with(Checker::kernel);
    let (result, samples) = observe(|| kernel.recheck(&proposal));
    if result.is_ok() {
        assert_eq!(samples.len(), proposal.headers.len());
    }
    (result, samples.len())
}

impl Session {
    fn check(&mut self, p: &Program) -> Run {
        self.check_with(p, Reuse::Reads)
    }

    fn check_with(&mut self, p: &Program, policy: Reuse) -> Run {
        // Retain Prefix as the full restoration control. A hit requires the
        // entire linked program, not just equal headers or equal source text.
        let exact = self.0.as_ref().filter(|old| &old.source == p);
        if policy == Reuse::Reads
            && let Some(old) = exact
        {
            let (result, replayed) =
                replay(Checker::submission_from(p, &old.state, old.globals.iter()));
            return Run {
                prefix: p.items.len(),
                reused: p.items.len(),
                rechecked: Vec::new(),
                examined: 0,
                rebase: rebase::Stats::default(),
                suffix: 0,
                replayed,
                types: old.displays.clone(),
                result: result.map_err(|e| vec![e]),
            };
        }
        let mut s = PRELUDE.with(Checker::prelude_context);
        s.builtin = false;
        s.verbose_diagnostics = true;
        s.header_marks = Some(Vec::with_capacity(p.items.len()));
        let mut batch = Batch::new(p);
        let mut cursor = 0;
        let mut prefix = 0;
        let mut reused = 0;
        let mut rechecked = Vec::new();
        let mut examined = 0;
        let mut ids = Rebase::default();
        let mut reads = Vec::with_capacity(p.items.len());
        let mut changed = Changed::default();
        if let Some(old) = self.0.as_ref().filter(|old| old.compatible(p)) {
            let same_imports = old.source.dictionary_imports == p.dictionary_imports;
            while cursor < p.items.len() && cursor < old.source.items.len() {
                let (shifts, visited) = old.matching(p, cursor, same_imports, &changed);
                examined += visited;
                if cursor == 0 {
                    prefix = shifts.len();
                }
                if old.restore(&mut s, p, cursor, &shifts, &ids).is_none() {
                    // An untranslatable ID or span can occur halfway through
                    // restoration. Discard all partial state before retrying.
                    assert_ne!(policy, Reuse::Prefix);
                    return self.check_with(p, Reuse::Prefix);
                }
                reads.extend_from_slice(&old.reads[cursor..cursor + shifts.len()]);
                reused += shifts.len();
                cursor += shifts.len();
                if policy == Reuse::Prefix {
                    break;
                }
                let (Some(before), Some(after)) =
                    (old.source.items.get(cursor), p.items.get(cursor))
                else {
                    break;
                };
                match (&before.kind, &after.kind) {
                    // Rebuild a family as a unit. Check the actual branch
                    // names and generated layouts in bridge, not just syntax.
                    (ItemKind::Data(a, pa, ca), ItemKind::Data(b, pb, cb))
                        if a == b && pa == pb && ca.len() == cb.len() =>
                    {
                        ()
                    }
                    (ItemKind::Def(a, _), ItemKind::Def(b, _))
                    | (ItemKind::Signature(a, _), ItemKind::Signature(b, _))
                        if a == b =>
                    {
                        ()
                    }
                    _ => break,
                }
                let id = if cursor == 0 {
                    s.fresh.get()
                } else {
                    old.marks[cursor - 1].0
                };
                rechecked.push(cursor);
                reads.extend(header_reads(|| {
                    s.elaborate_range(&mut batch, cursor..cursor + 1)
                }));
                cursor += 1;
                if old
                    .bridge(&s, cursor - 1, id, &mut ids, &mut changed)
                    .is_none()
                    || (policy == Reuse::Equal
                        && (!changed.bodies.is_empty()
                            || !changed.types.is_empty()
                            || !changed.layouts.is_empty()))
                {
                    break;
                }
            }
        }
        assert!(
            examined <= p.items.len(),
            "incremental matching revisited a header candidate"
        );
        let rebase = ids.stats();
        let suffix = p.items.len() - cursor;
        assert_eq!(reused + rechecked.len() + suffix, p.items.len());
        if cursor < p.items.len() {
            reads.extend(header_reads(|| {
                s.elaborate_range(&mut batch, cursor..p.items.len())
            }));
        }
        s.finish_info(p);
        if !s.report.errors.is_empty() {
            return Run {
                prefix,
                reused,
                rechecked,
                examined,
                rebase,
                suffix,
                replayed: 0,
                types: s.report.types,
                result: Err(s.report.errors),
            };
        }
        let marks = s.header_marks.take().unwrap();
        assert_eq!(marks.len(), p.items.len());
        assert_eq!(reads.len(), p.items.len());
        assert_eq!(s.globals.reads.len(), p.items.len());
        let (result, replayed) = replay(s.submission(p));
        if result.is_ok() && exact.is_none() {
            self.0 = Some(Snapshot {
                source: p.clone(),
                displays: s.report.types.clone(),
                marks,
                reads,
                registrations: s.dictionaries.registrations,
                list_origins: s.list_origins,
                globals: s.globals,
                state: s.state,
                proofs: s.proof_signatures,
                binders: s.dictionaries.binders,
                simplified_lists: s.simplified_text_lists.into_inner(),
            });
        }
        Run {
            prefix,
            reused,
            rechecked,
            examined,
            rebase,
            suffix,
            replayed,
            types: s.report.types,
            result: result.map_err(|e| vec![e]),
        }
    }
}

// Compare raw executable terms (including IDs and usage masks), not just
// success or an example output. Diagnostics must point at the current edit.
fn agrees(session: &Session, p: &Program, run: &Run) {
    let (report, clean) = Checker::run(
        p,
        false,
        VerifyOptions {
            verbose: true,
            explain: false,
        },
    );
    assert_eq!(report.types, run.types);
    match (&run.result, clean) {
        (Ok(a), Some(b)) => {
            // Export can erase an entire proof. Independently elaborate the
            // uncut source and compare the actual pre-replay proposal too.
            let warm = session.0.as_ref().unwrap();
            assert!(warm.source == *p);
            assert_eq!(warm.displays, report.types);
            let mut cold = PRELUDE.with(|base| base.prelude_context());
            cold.builtin = false;
            cold.verbose_diagnostics = true;
            cold.header_marks = Some(Vec::new());
            let reads = header_reads(|| cold.elaborate(p));
            assert!(cold.report.errors.is_empty());
            assert_eq!(warm.reads, reads);
            assert_eq!(warm.globals.reads, cold.globals.reads);
            assert_eq!(warm.registrations, cold.dictionaries.registrations);
            assert_eq!(warm.marks, *cold.header_marks.as_ref().unwrap());
            assert_eq!(warm.list_origins, cold.list_origins);
            assert_eq!(warm.proofs, cold.proof_signatures);
            assert_eq!(warm.binders, cold.dictionaries.binders);
            assert_eq!(warm.state.entry, cold.entry);
            assert_eq!(warm.state.recursors, cold.recursors);
            assert_eq!(warm.state.families, cold.families);
            assert!(warm.state.constructors == cold.constructors);
            assert!(warm.state.text_lists == cold.text_lists);
            assert!(warm.simplified_lists == *cold.simplified_text_lists.borrow());
            assert!(warm.state.signatures == cold.signatures);
            assert_eq!(warm.state.defs.len(), cold.defs.len());
            for (name, body) in &cold.defs {
                assert!(warm.state.defs[name] == *body, "body of {name}");
            }
            assert_eq!(warm.globals.len(), cold.globals.len());
            for (name, binding) in &cold.globals {
                let cached = &warm.globals[name];
                assert!(cached.ty == binding.ty, "type of {name}");
                assert_eq!(cached.span, binding.span, "span of {name}");
                assert_eq!(cached.role, binding.role, "role of {name}");
            }
            assert_eq!(run.replayed, p.items.len());
            assert_executable(a, &b);
        }
        (Err(errors), None) => assert_eq!(*errors, report.errors),
        (Err(errors), Some(_)) => panic!("warm rejected: {errors:?}"),
        (Ok(_), None) => panic!("cold rejected: {:?}", report.errors),
    }
}

#[test]
#[ignore = "set CENSUS_FILE and optionally CENSUS_MATHLIB"]
fn project() -> anyhow::Result<()> {
    let mut session = Session::default();
    PRELUDE.with(|_| ());
    for (pass, edit, policy) in [
        ("cold", None, Reuse::Reads),
        ("restore", None, Reuse::Prefix),
        ("unchanged", None, Reuse::Reads),
        ("wider", Some(0), Reuse::Reads),
        ("same-width", Some(1), Reuse::Reads),
    ] {
        let p = census::linked_project(|text| {
            if let Some(n) = edit {
                // Re-link changed source entirely in memory. A longer entry
                // shifts imports' absolute spans even when their text is fixed.
                let file = naktam_syntax::parse(text).unwrap();
                let ItemKind::Def(_, body) = &file.items.last().unwrap().kind else {
                    panic!("expected a final definition")
                };
                let span = body.span.clone().unwrap();
                let block = format!("{{ probeLocal = {n}; {} }}", &text[span.clone()]);
                text.replace_range(span, &block);
            }
        })?;
        let start = Instant::now();
        let run = session.check_with(&p, policy);
        eprintln!(
            "{pass} reused={} examined={} replayed={} elapsed_ms={}",
            run.reused,
            run.examined,
            run.replayed,
            start.elapsed().as_millis()
        );
        agrees(&session, &p, &run);
        assert!(run.result.is_ok());
        if matches!(pass, "restore" | "unchanged") {
            assert_eq!(run.reused, p.items.len());
        }
    }
    Ok(())
}

// Unlike the single-workspace probes, each entry has its own manifest,
// package routes and source lock. Only the proposal session survives a step.
#[test]
#[ignore = "set CENSUS_SERIES to a path list of offline entries; see docs/DEMAND.md"]
fn series() -> anyhow::Result<()> {
    let paths = std::env::var_os("CENSUS_SERIES")
        .ok_or_else(|| anyhow::anyhow!("missing CENSUS_SERIES"))?;
    let mut session = Session::default();
    PRELUDE.with(|_| ());
    for (index, path) in std::env::split_paths(&paths).enumerate() {
        let start = Instant::now();
        let (db, ws, root) = census::load_entry(&path, |_| {})?;
        let load = start.elapsed();
        let start = Instant::now();
        let bundle = naktam_db::link(&db, ws, root);
        let p = bundle
            .program
            .as_ref()
            .map_err(|d| anyhow::anyhow!("{}", bundle.render(d)))?;
        let link = start.elapsed();
        let start = Instant::now();
        let run = session.check(p);
        let elapsed = start.elapsed();
        agrees(&session, p, &run);
        let header = |i: usize| {
            p.items.get(i).map_or("-", |item| match &item.kind {
                ItemKind::Def(n, _) | ItemKind::Signature(n, _) | ItemKind::Data(n, ..) => n,
            })
        };
        for &i in &run.rechecked {
            eprintln!("rechecked {index} {i} {}", header(i));
        }
        let first = header(run.prefix);
        eprintln!(
            "series index={index} headers={} prefix={} reused={} examined={} suffix={} replayed={} errors={} load_us={} link_us={} check_us={} first={first}",
            p.items.len(),
            run.prefix,
            run.reused,
            run.examined,
            run.suffix,
            run.replayed,
            run.result.as_ref().err().map_or(0, Vec::len),
            load.as_micros(),
            link.as_micros(),
            elapsed.as_micros()
        );
    }
    Ok(())
}

// Exercise early and middle definitions even when they come from embedded Std.
// A redundant block is a linked-AST edit, not a rewrite of any checkout.
#[test]
#[ignore = "set CENSUS_FILE and optionally CENSUS_MATHLIB"]
fn positions() -> anyhow::Result<()> {
    let original = census::linked_project(|_| {})?;
    let mut session = Session::default();
    assert!(session.check(&original).result.is_ok());
    for start in [0, original.items.len() / 2] {
        let mut p = original.clone();
        let (i, name, body) = p
            .items
            .iter_mut()
            .enumerate()
            .skip(start)
            .find_map(|(i, item)| {
                if let ItemKind::Def(name, body) = &mut item.kind {
                    Some((i, name, body))
                } else {
                    None
                }
            })
            .unwrap();
        eprintln!("position={i} name={name}");
        *body = E::Block(Vec::new(), Box::new(body.clone())).into();
        for policy in [Reuse::Prefix, Reuse::Equal] {
            let old_id = session.0.as_ref().unwrap().marks[i].0;
            let start = Instant::now();
            let run = session.check_with(&p, policy);
            eprintln!(
                "policy={policy:?} prefix={} reused={} examined={} replayed={} elapsed_ms={}",
                run.prefix,
                run.reused,
                run.examined,
                run.replayed,
                start.elapsed().as_millis()
            );
            agrees(&session, &p, &run);
            assert!(run.result.is_ok());
            let new_id = session.0.as_ref().unwrap().marks[i].0;
            eprintln!("cursor={old_id}->{new_id}");
            eprintln!("rebase={:?}", run.rebase);
            let restored = session.check(&original);
            agrees(&session, &original, &restored);
            assert!(restored.result.is_ok());
        }
    }
    Ok(())
}

// Accumulate early, middle and late linked edits before reversing them.
// This exercises several rebase intervals in one snapshot, not just independent
// forward/reverse edits. Every boundary is checked against clean elaboration and
// independent kernel replay by `agrees`.
#[test]
#[ignore = "set CENSUS_FILE and optionally CENSUS_MATHLIB"]
fn composed_positions() -> anyhow::Result<()> {
    let original = census::linked_project(|_| {})?;
    let mut session = Session::default();
    assert!(session.check(&original).result.is_ok());
    let mut edited = original.clone();
    for start in [0, original.items.len() / 3, original.items.len() * 2 / 3] {
        let (i, name, body) = edited
            .items
            .iter_mut()
            .enumerate()
            .skip(start)
            .find_map(|(i, item)| {
                if let ItemKind::Def(name, body) = &mut item.kind {
                    Some((i, name.clone(), body))
                } else {
                    None
                }
            })
            .unwrap();
        *body = E::Block(Vec::new(), Box::new(body.clone())).into();
        let old_cursor = session.0.as_ref().unwrap().marks[i].0;
        let check_started = Instant::now();
        let run = session.check_with(&edited, Reuse::Equal);
        let check_elapsed = check_started.elapsed();
        eprintln!(
            "edit position={i} name={name} reused={} examined={} replayed={} elapsed_ms={} cursor={}->{}",
            run.reused,
            run.examined,
            run.replayed,
            check_elapsed.as_millis(),
            old_cursor,
            session.0.as_ref().unwrap().marks[i].0
        );
        agrees(&session, &edited, &run);
        assert!(run.result.is_ok());
        eprintln!("rebase={:?}", run.rebase);
        assert!(run.reused > i, "failed to rejoin after {name}");
    }
    let restored = session.check(&original);
    agrees(&session, &original, &restored);
    assert!(restored.result.is_ok());
    eprintln!(
        "reverse reused={} replayed={}",
        restored.reused, restored.replayed
    );
    eprintln!("reverse rebase={:?}", restored.rebase);
    Ok(())
}

// Edit a real imported source through Salsa, not the linked syntax. Unlike
// embedded Std, these modules can be edited by the caller workspace.
#[test]
#[ignore = "set CENSUS_FILE and optionally CENSUS_MATHLIB; requires a workspace import"]
fn imports() -> anyhow::Result<()> {
    use naktam_db::link;
    let (mut db, ws, root) = census::loaded_project(|_| {})?;
    let bundle = link(&db, ws, root);
    let p = bundle.program.as_ref().unwrap();
    let mut session = Session::default();
    assert!(session.check(p).result.is_ok());
    let (i, dep, name_span) = p
        .items
        .iter()
        .enumerate()
        .filter_map(|(i, item)| {
            let ItemKind::Def(..) = &item.kind else {
                return None;
            };
            let (file, span) = bundle.locate(&item.name_span);
            let dep = *ws.sources(&db).get(&file.path)?;
            (dep != root).then_some((i, dep, span))
        })
        .min_by_key(|(i, ..)| i.abs_diff(p.items.len() / 2))
        .expect("expected a non-Std dependency");
    let path = bundle.locate(&p.items[i].name_span).0.path.clone();
    let source = dep.text(&db).clone();
    let parsed = naktam_syntax::parse(&source)?;
    let offset = parsed
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Def(_, body) if item.name_span == name_span => {
                Some(body.span.as_ref()?.start)
            }
            _ => None,
        })
        .unwrap();
    let mut edit = source.clone();
    edit.insert_str(offset, "  ");
    let mut invalid = edit.clone();
    invalid.insert_str(
        parsed.items[0].name_span.start,
        "unusedBroken : 1 === 2\nunusedBroken = Refl\n",
    );
    eprintln!("import={path} position={i}");
    for (case, text) in [
        ("spaces", edit.clone()),
        ("unused-proof", invalid),
        ("undo", edit),
    ] {
        dep.edit(&mut db, text);
        let bundle = link(&db, ws, root);
        let p = bundle
            .program
            .as_ref()
            .map_err(|d| anyhow::anyhow!("{}", bundle.render(d)))?;
        let run = session.check(p);
        agrees(&session, p, &run);
        eprintln!(
            "case={case} headers={} prefix={} reused={} replayed={}",
            p.items.len(),
            run.prefix,
            run.reused,
            run.replayed
        );
        if case == "unused-proof" {
            let errors = run.result.unwrap_err();
            let (file, span) = bundle.locate(errors[0].span.as_ref().unwrap());
            assert_eq!(file.path, path);
            assert_eq!(&file.text[span], "Refl");
        } else {
            assert!(run.result.is_ok());
            if case == "spaces" {
                assert_eq!(run.prefix, i);
            }
            assert_eq!(run.reused, p.items.len() - usize::from(case == "spaces"));
        }
    }
    Ok(())
}

// Reparse and relink an imported source. The two spellings should give
// different bodies at the same type. Do not time linking or the clean oracles.
#[test]
#[ignore = "set CENSUS_FILE, EDIT_FILE, EDIT_FROM and EDIT_TO; see docs/DEMAND.md"]
fn bodies() -> anyhow::Result<()> {
    use std::env::var;
    let (mut db, ws, root) = census::loaded_project(|_| {})?;
    let path = var("EDIT_FILE")?;
    let from = var("EDIT_FROM")?;
    let to = var("EDIT_TO")?;
    let mut deps = ws
        .sources(&db)
        .iter()
        .filter(|(name, dep)| **dep != root && name.ends_with(&path));
    let (_, &dep) = deps.next().expect("missing import");
    assert!(deps.next().is_none(), "ambiguous import suffix");
    let text = dep.text(&db).clone();
    assert_eq!(text.matches(&from).count(), 1);
    let original = naktam_db::link(&db, ws, root)
        .program
        .as_ref()
        .unwrap()
        .clone();
    dep.edit(&mut db, text.replace(&from, &to));
    let bundle = naktam_db::link(&db, ws, root);
    let p = bundle
        .program
        .as_ref()
        .map_err(|d| anyhow::anyhow!("{}", bundle.render(d)))?;
    let mut session = Session::default();
    assert!(session.check(&original).result.is_ok());
    let old = session.0.as_ref().unwrap();
    let i = old.matching(p, 0, false, &Changed::default()).0.len();
    let ItemKind::Def(name, _) = &p.items[i].kind else {
        panic!("expected definition edit")
    };
    let body = old.state.defs[name].clone();
    let readers = old.reads[i + 1..]
        .iter()
        .filter(|rs| rs.bodies.contains(name))
        .count();
    eprintln!(
        "name={name} position={i} readers={readers} headers={}",
        p.items.len()
    );
    for (j, rs) in old
        .reads
        .iter()
        .enumerate()
        .skip(i + 1)
        .filter(|(_, rs)| rs.bodies.contains(name))
        .take(12)
    {
        let (ItemKind::Def(n, _) | ItemKind::Signature(n, _) | ItemKind::Data(n, ..)) =
            &p.items[j].kind;
        eprintln!(
            "reader={j} {n} reads={} cache_delta={}",
            rs.bodies.len(),
            old.marks[j].1 - old.cache_count(j)
        );
    }
    for policy in [Reuse::Equal, Reuse::Reads] {
        let start = Instant::now();
        let run = session.check_with(p, policy);
        eprintln!(
            "policy={policy:?} prefix={} reused={} examined={} replayed={} elapsed_ms={}",
            run.prefix,
            run.reused,
            run.examined,
            run.replayed,
            start.elapsed().as_millis()
        );
        agrees(&session, p, &run);
        assert!(run.result.is_ok());
        assert!(session.0.as_ref().unwrap().state.defs[name] != body);
        if run.suffix > 0 && run.suffix < p.items.len() {
            let index = p.items.len() - run.suffix;
            let (ItemKind::Def(n, _) | ItemKind::Signature(n, _) | ItemKind::Data(n, ..)) =
                &p.items[index - 1].kind;
            eprintln!("suffix={} after={n} position={}", run.suffix, index - 1);
        }
        if policy == Reuse::Equal {
            assert_eq!(run.reused, i);
        }
        let back = session.check(&original);
        agrees(&session, &original, &back);
        assert!(back.result.is_ok());
    }
    Ok(())
}

// Profile only the kernel, without the per-header unfolding census. The paired
// plain pass includes no clocks inside normalizations and uses a new seed too.
#[test]
#[ignore = "set CENSUS_FILE and optionally CENSUS_MATHLIB"]
fn phases() -> anyhow::Result<()> {
    use naktam_kernel::testing::{compare_substitutions, profile};
    let p = census::linked_project(|_| {})?;
    let mut session = Session::default();
    let first = session.check(&p);
    let ((), count) = compare_substitutions(|| agrees(&session, &p, &first));
    eprintln!("compared_substitutions={count}");
    assert!(first.result.is_ok());
    let old = session.0.as_ref().unwrap();
    let proposal = Checker::submission_from(&p, &old.state, old.globals.iter());
    let kernel = PRELUDE.with(Checker::kernel);
    let (result, captures) = naktam_kernel::testing::capture_census(|| kernel.recheck(&proposal));
    assert_executable(first.result.as_ref().unwrap(), &result?);
    eprintln!("capture={captures:?}");
    for _ in 0..3 {
        let kernel = PRELUDE.with(Checker::kernel);
        let start = Instant::now();
        let plain = kernel.recheck(&proposal)?;
        let elapsed = start.elapsed();
        let kernel = PRELUDE.with(Checker::kernel);
        let (result, timing) = profile(kernel, &proposal);
        let checked = result?;
        assert_executable(&plain, &checked);
        assert_executable(first.result.as_ref().unwrap(), &checked);
        eprintln!(
            "plain_us={} replay_us={} replay_nf_us={} replay_calls={} export_us={} export_nf_us={} export_calls={}",
            elapsed.as_micros(),
            timing.replay.elapsed.as_micros(),
            timing.replay.normalization.as_micros(),
            timing.replay.calls,
            timing.export.elapsed.as_micros(),
            timing.export.normalization.as_micros(),
            timing.export.calls
        );
        eprintln!(
            "work_us validation={} scope_scan={} preflight={} checking={} data={} serialization={} comparison={} comparisons={} substitution={} substitutions={}",
            timing.work.validation.as_micros(),
            timing.work.scope_scan.as_micros(),
            timing.work.preflight.as_micros(),
            timing.work.checking.as_micros(),
            timing.work.data.as_micros(),
            timing.work.serialization.as_micros(),
            timing.work.comparison.as_micros(),
            timing.work.comparison_calls,
            timing.work.substitution.as_micros(),
            timing.work.substitution_calls
        );
        eprintln!("calls={:?}", timing.calls);
        eprintln!("nf_roots={:?}", timing.nf_roots);
        eprintln!("nf_by_root={:?}", timing.nf_by_root);
        let mut nf_constants: Vec<_> = timing.nf_constants.iter().collect();
        nf_constants.sort_by_key(|(_, count)| std::cmp::Reverse(**count));
        eprintln!(
            "nf constants={} repeated={} top={:?}",
            nf_constants.len(),
            nf_constants.iter().map(|(_, count)| **count).sum::<usize>() - nf_constants.len(),
            nf_constants.iter().take(12).collect::<Vec<_>>()
        );
        let mut nf_app_heads: Vec<_> = timing.nf_app_heads.iter().collect();
        nf_app_heads.sort_by_key(|(_, (_, elapsed, _))| std::cmp::Reverse(*elapsed));
        eprintln!(
            "nf app heads top by time={:?}",
            nf_app_heads.iter().take(16).collect::<Vec<_>>()
        );
        eprintln!(
            "application arguments={} dependent={} normalized={}",
            timing.work.application_arguments,
            timing.work.application_dependent,
            timing.work.application_normalized
        );
        eprintln!(
            "substitution nodes={} replacements={} capture_fallbacks={}",
            timing.work.substitution_nodes,
            timing.work.substitution_replacements,
            timing.work.substitution_capture_fallbacks
        );
    }
    Ok(())
}
fn assert_executable(a: &Executable, b: &Executable) {
    assert_eq!(a.order, b.order);
    assert!(a.definitions == b.definitions);
    assert!(a.definition_types == b.definition_types);
    assert_eq!(a.recursors, b.recursors);
    assert_eq!(a.layouts, b.layouts);
    assert_eq!(a.entry, b.entry);
    assert_eq!(a.entry_type, b.entry_type);
    assert_eq!(a.keys, b.keys);
    assert_eq!(a.stores, b.stores);
    assert_eq!(a.host_layouts, b.host_layouts);
    assert_eq!(a.erased_prefixes, b.erased_prefixes);
    assert!(a.integers == b.integers && a.list_operations == b.list_operations);
}
