//! Elaborate adjacent, independent value modules against an identical prefix.
//! Only closed proposals cross the join. No worker produces an Executable:
//! the complete linked stream still goes through the original ordered replay.
use super::*;
use std::ops::Range;

pub(super) fn owner(item: &Item) -> &str {
    let (ItemKind::Signature(n, _) | ItemKind::Def(n, _) | ItemKind::Data(n, ..)) = &item.kind;
    dictionary::namespace(n)
}

// Keep the linker's order. Data declarations also generate eliminators and
// layouts, so they and the entry module are barriers. Direct imports include
// re-exports and candidates even when an import pattern skips their names.
fn groups(p: &Program, width: usize) -> Vec<Vec<Range<usize>>> {
    let mut groups = Vec::new();
    let mut pending = Vec::new();
    let mut owners = BTreeSet::new();
    let mut start = 0;
    for items in p.items.chunk_by(|a, b| owner(a) == owner(b)) {
        let module = owner(&items[0]);
        let end = start + items.len();
        // Deep-copying a large proposal for tiny modules is more expensive
        // than checking them. Require substantial work relative to the prefix.
        let barrier = items.len() < 32 + start / 32
            || module.is_empty()
            || module.starts_with('#')
            || items
                .iter()
                .any(|item| matches!(item.kind, ItemKind::Data(..)));
        let depends = p.dictionary_imports.get(module).is_some_and(|imports| {
            imports
                .iter()
                .any(|name| owners.contains(dictionary::namespace(name)))
        });
        if !pending.is_empty() && (barrier || depends || pending.len() == width) {
            groups.push(std::mem::take(&mut pending));
            owners.clear();
        }
        if barrier {
            groups.push(vec![start..end]);
        } else {
            owners.insert(module);
            pending.push(start..end);
        }
        start = end;
    }
    if !pending.is_empty() {
        groups.push(pending);
    }
    groups
}

// Preserve the exact sequential binder numbering. Common-prefix IDs stay
// fixed; move all newer binders and their uses together. Never infer the
// provenance of a generated binder spelling or accept an open proposal.
fn relocate(t: &mut Term, base: Id, offset: Id) -> Option<()> {
    t.closed().then_some(())?;
    renumber(t, &|i| {
        if i <= base {
            Some(i)
        } else {
            i.checked_add(offset)
        }
    })
}

pub(super) fn renumber(t: &mut Term, map: &impl Fn(Id) -> Option<Id>) -> Option<()> {
    match t {
        Local(i, name) | Lam(i, name, _) | Pi(_, i, name, ..) => {
            let new = map(*i)?;
            if new != *i && name.starts_with('_') && *name == format!("_{i}") {
                return None;
            }
            *i = new;
        }
        _ => (),
    }
    match t {
        Pi(_, _, _, a, b) | Ann(a, b) => {
            renumber(a, map)?;
            renumber(b, map)?;
        }
        Lam(_, _, body) => renumber(body, map)?,
        App(f, xs) => {
            renumber(std::sync::Arc::make_mut(f), map)?;
            for x in xs {
                renumber(x, map)?;
            }
        }
        List(xs) => {
            for x in xs {
                renumber(x, map)?;
            }
        }
        Const(_) | Text(_) | Nat(_) | Local(..) => (),
        Meta(_) | Certificate(_) | Case(..) => return None,
    }
    Some(())
}

impl Checker {
    fn sibling(&self) -> Self {
        let mut s = self.prelude_context();
        s.builtin = false;
        s.verbose_diagnostics = self.verbose_diagnostics;
        s.dictionaries
            .inductives
            .clone_from(&self.dictionaries.inductives);
        s.proof_signatures.clone_from(&self.proof_signatures);
        s.state.signatures.clone_from(&self.state.signatures);
        s.state.text_lists.clone_from(&self.state.text_lists);
        s.simplified_text_lists
            .clone_from(&self.simplified_text_lists);
        s
    }

    // Validate and relocate the entire result before mutating the receiver.
    // On uncertainty, check the module again at its exact serial position.
    fn merge_module(&mut self, mut other: Self, items: &[Item], base: Id) -> Option<()> {
        if !other.report.errors.is_empty() {
            return None;
        }
        let offset = self.fresh.get().checked_sub(base)?;
        let end = other.fresh.get().checked_add(offset)?;
        enum Proposal<'a> {
            Signature(&'a str, Term),
            Definition(&'a str, Binding, Term),
        }
        let mut signatures = BTreeSet::new();
        let mut proposals = Vec::with_capacity(items.len());
        for item in items {
            match &item.kind {
                ItemKind::Signature(n, _) => {
                    if self.signatures.contains_key(n) || !signatures.insert(n) {
                        return None;
                    }
                    let mut ty = other.signatures.remove(n)?;
                    relocate(&mut ty, base, offset)?;
                    proposals.push(Proposal::Signature(n, ty));
                }
                ItemKind::Def(n, _) => {
                    if self.globals.contains_key(n) {
                        return None;
                    }
                    signatures.remove(n);
                    let mut body = Bodies::new(&other.state).get(n)?.clone();
                    let mut binding = other.globals.get(n)?.clone();
                    relocate(&mut body, base, offset)?;
                    relocate(&mut binding.ty, base, offset)?;
                    proposals.push(Proposal::Definition(n, binding, body));
                }
                _ => return None,
            }
        }
        if !signatures.is_empty() {
            return None;
        }
        for (id, span) in other.dictionaries.binders {
            if id > base {
                self.dictionaries.binders.insert(id + offset, span);
            }
        }
        for proposal in proposals {
            match proposal {
                Proposal::Signature(n, ty) => {
                    self.signatures.insert(n.into(), ty);
                    if other.proof_signatures.contains(n) {
                        self.proof_signatures.insert(n.into());
                    }
                }
                Proposal::Definition(n, binding, body) => {
                    self.globals.insert(n.into(), binding);
                    self.define(n.into(), body);
                    if let Some(ty) = self.state.signatures.get(n) {
                        self.dictionaries.register(
                            &self.globals[n],
                            ty,
                            Bodies::new(&self.state),
                            false,
                        );
                    }
                }
            }
        }
        self.fresh.set(end);
        self.state
            .text_lists
            .get_mut()
            .extend(other.state.text_lists.into_inner());
        self.simplified_text_lists
            .get_mut()
            .extend(other.simplified_text_lists.into_inner());
        self.report.types.extend(other.report.types);
        Some(())
    }

    // A newly cached normalization can change conversion fuel (and fresh
    // names) even for a sibling that imports only the shared prefix. These
    // caches only grow; after a change use the exact serial context.
    fn cache_sizes(&self) -> (usize, usize) {
        (
            self.state.text_lists.borrow().len(),
            self.simplified_text_lists.borrow().len(),
        )
    }

    pub(super) fn elaborate_modules(&mut self, p: &Program, width: usize) {
        if width < 2 {
            return self.elaborate(p);
        }
        let mut batch = Batch::new(p);
        for ranges in groups(p, width) {
            if ranges.len() < 2 || !self.report.errors.is_empty() {
                for range in ranges {
                    self.elaborate_range(&mut batch, range);
                }
                continue;
            }
            let base = self.fresh.get();
            let caches = self.cache_sizes();
            let mut jobs = vec![];
            for range in &ranges[1..] {
                jobs.push((self.sibling(), range.clone()));
            }
            jobs.insert(0, (std::mem::take(self), ranges[0].clone()));
            let mut results = naktam_core::parallel::map(jobs, |(mut s, range)| {
                let mut batch = Batch::new(p);
                s.elaborate_range(&mut batch, range);
                (s, batch.failed)
            })
            .into_iter();
            (*self, batch.failed) = results.next().unwrap();
            for (range, (result, _)) in ranges.into_iter().skip(1).zip(results) {
                if !self.report.errors.is_empty()
                    || self.cache_sizes() != caches
                    || self
                        .merge_module(result, &p.items[range.clone()], base)
                        .is_none()
                {
                    self.elaborate_range(&mut batch, range);
                }
            }
        }
        self.finish_info(p);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use naktam_db::{Database, Workspace, link};

    fn program(bad: &str) -> Program {
        let mut db = Database::default();
        let ws = Workspace::new(&db, BTreeMap::new());
        ws.put(
            &mut db,
            "/Api.nk".into(),
            "Tag ::= { Mark : Nat -> Tag; }\n{ Tag, Mark }".into(),
            vec![],
        );
        for name in ["A", "B", "C"] {
            let mut src = String::from("!{ T = \"Api.nk\" }\n");
            if name == "C" {
                src = "!{ T = \"Api.nk\", B = \"B.nk\" }\n".into();
            }
            for i in 0..21 {
                let body = if i == 4 && bad.contains(name) {
                    "True"
                } else {
                    "x + 1"
                };
                src.push_str(&format!("f{i} : Nat -> Nat\nf{i} = x => {body}\n"));
            }
            src.push_str("inject : @{a : Type} -> a -> a\ninject = x => x\n");
            if name == "B" {
                src.push_str("instance : T.Tag\ninstance = T.Mark 7\n{ f0, instance }");
            } else if name == "C" {
                src.push_str("dep = B.f0 2\n{ f0, dep }");
            } else {
                src.push_str("{ f0 }");
            }
            ws.put(&mut db, format!("/{name}.nk"), src, vec![]);
        }
        let root = ws.put(&mut db, "/main.nk".into(), "!{ A = \"A.nk\", B = \"B.nk\", C = \"C.nk\", T = \"Api.nk\" }\nget : ?{tag : T.Tag} -> Nat -> T.Tag\nget = x => tag\nmain = get (A.f0 C.dep)".into(), vec![]);
        link(&db, ws, root).program.clone().unwrap()
    }

    #[test]
    fn independent_modules_match_serial_proposals_diagnostics_and_replay() {
        for bad in ["", "B", "AB"] {
            let p = program(bad);
            let waves = groups(&p, 4);
            let peers: Vec<_> = waves.iter().filter(|g| g.len() > 1).collect();
            assert_eq!(peers.len(), 1);
            assert_eq!(peers[0].len(), 2); // C imports B and cannot join its wave.
            if bad.is_empty() {
                // Check that a successful sibling really commits and is not
                // accidentally passing only via the serial retry path.
                let [a, b] = peers[0].as_slice() else {
                    unreachable!()
                };
                let mut left = PRELUDE.with(Checker::prelude_context);
                left.builtin = false;
                left.elaborate_range(&mut Batch::new(&p), 0..a.start);
                let mut right = left.sibling();
                let base = left.fresh.get();
                left.elaborate_range(&mut Batch::new(&p), a.clone());
                right.elaborate_range(&mut Batch::new(&p), b.clone());
                left.merge_module(right, &p.items[b.clone()], base).unwrap();
            }
            let run = |width| {
                let mut s = PRELUDE.with(Checker::prelude_context);
                s.builtin = false;
                s.elaborate_modules(&p, width);
                s
            };
            let serial = run(1);
            assert_eq!(
                serial.report.errors.is_empty(),
                bad.is_empty(),
                "{:?}",
                serial.report.errors
            );
            for width in [2, 4] {
                let actual = run(width);
                assert_eq!(actual.report, serial.report);
                assert_eq!(actual.fresh.get(), serial.fresh.get());
                assert_eq!(actual.state.defs, serial.state.defs);
                assert_eq!(actual.state.signatures, serial.state.signatures);
                assert_eq!(actual.dictionaries.binders, serial.dictionaries.binders);
                if bad.is_empty() {
                    let replay = |s: &Checker| {
                        PRELUDE
                            .with(Checker::kernel)
                            .recheck(&s.submission(&p))
                            .unwrap()
                    };
                    let a = replay(&serial);
                    let b = replay(&actual);
                    assert_eq!(a.definitions, b.definitions);
                    assert_eq!(a.definition_types, b.definition_types);
                    assert_eq!(a.order, b.order);
                }
            }
        }
    }
}
