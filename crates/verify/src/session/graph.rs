//! Rejoin complete imports in the new traversal order, including across
//! changed, inserted or deleted siblings. Only proposals cross the join.
use super::*;
use modules::owner;
use std::ops::{Bound, Range};

fn imports(p: &Program) -> &[Item] {
    let n = p.items.iter().take_while(|i| !owner(i).is_empty()).count();
    &p.items[..n]
}

// Some built-in elaboration paths can ask about these bindings even without a
// source reference. Keep those projects and private namespaces prefix-only.
fn ranges(items: &[Item]) -> Option<BTreeMap<&str, Range<usize>>> {
    let mut result = BTreeMap::new();
    let mut start = 0;
    for group in items.chunk_by(|a, b| owner(a) == owner(b)) {
        let ns = owner(&group[0]);
        let end = start + group.len();
        if group.iter().any(|item| matches!(&item.kind, ItemKind::Data(_, _, fields) if fields.iter().any(|(name, _)| dictionary::namespace(name) != ns)))
            || ns.is_empty()
            || ns.starts_with('#')
            || matches!(ns, "Std.Build" | "Std.Defaults" | "Std.RecordGadt")
            || result.insert(ns, start..end).is_some()
        {
            return None;
        }
        start = end;
    }
    Some(result)
}

struct Hit {
    source: Range<usize>,
    start: usize,
    delta: isize,
}

pub(super) struct Plan {
    hits: Vec<Hit>,
    links: BTreeMap<(usize, usize), isize>,
}

impl Plan {
    pub(super) fn new(old: &Checkpoint, p: &Program) -> Option<Self> {
        let before = imports(&old.source);
        let after = imports(p);
        if before.is_empty()
            || after.is_empty()
            || (before == after && old.source.dictionary_imports == p.dictionary_imports)
            || old.marks[before.len() - 1].1 != 0
        {
            return None;
        }
        let from = ranges(before)?;
        let to = ranges(after)?;
        let mut clean = BTreeSet::new();
        let mut hits = vec![];
        let mut links = BTreeMap::new();
        let mut rejoins = false;
        let mut contiguous = 0;
        let mut first_delta = None;
        'module: for group in after.chunk_by(|a, b| owner(a) == owner(b)) {
            let ns = owner(&group[0]);
            let Some(source) = from.get(ns) else {
                continue;
            };
            let target = &to[ns];
            // The lexical closure includes misses, patterns, locally shadowable
            // names and the entire dictionary scope (not just chosen evidence).
            // A newly appearing namespace is not an unchanged negative lookup.
            let allowed = |name: &str| {
                let name = name
                    .strip_prefix("#prelude.")
                    .or_else(|| name.strip_prefix("#family."))
                    .or_else(|| name.strip_prefix("#familyTable."))
                    .unwrap_or(name);
                let dep = dictionary::namespace(name);
                dep == ns
                    || match (from.get(dep), to.get(dep)) {
                        (None, None) => true,
                        (Some(r), Some(_)) => r.start < source.start && clean.contains(dep),
                        _ => false,
                    }
            };
            let scope = p.dictionary_imports.get(ns);
            if source.len() != group.len()
                || old.source.dictionary_imports.get(ns) != scope
                || scope.is_some_and(|names| names.iter().any(|name| !allowed(name)))
            {
                continue;
            }
            let delta = group[0]
                .name_span
                .start
                .checked_signed_diff(before[source.start].name_span.start)?;
            for (i, item) in source.clone().zip(group) {
                let mut moved = before[i].clone();
                if relocate::checked(&mut moved, delta, &allowed).is_none() || moved != *item {
                    continue 'module;
                }
            }
            // If order and editor offsets agree, prefer the finer header-level
            // prefix path. It can also restore part of an edited module.
            if source.start != contiguous
                || target.start != contiguous
                || (old.editor.is_some() && *first_delta.get_or_insert(delta) != delta)
            {
                rejoins = true;
            }
            contiguous = target.end;
            clean.insert(ns);
            if old.editor.is_some() {
                // An implicit argument can be opened at its dictionary
                // binder's location in a different file.
                let lo = old.marks[..source.start].last().map_or(0, |m| m.0);
                let hi = old.marks[source.end - 1].0;
                for (_, span) in old
                    .binders
                    .range((Bound::Excluded(lo), Bound::Included(hi)))
                {
                    if let Some(loc) = span {
                        links.insert((loc.start, loc.end), delta);
                    }
                }
                for item in &before[source.clone()] {
                    let mut add = |loc: &Span| {
                        let prior = links.insert((loc.start, loc.end), delta);
                        prior.is_none_or(|d| d == delta).then_some(())
                    };
                    add(&item.name_span)?;
                    if let ItemKind::Data(_, _, ctors) = &item.kind {
                        for (_, ty) in ctors {
                            if let Some(span) = &ty.binding {
                                add(span)?;
                            }
                        }
                    }
                }
            }
            hits.push(Hit {
                source: source.clone(),
                start: target.start,
                delta,
            });
        }
        rejoins.then_some(Self { hits, links })
    }

    pub(super) fn restore(
        &self,
        old: &Checkpoint,
        s: &mut Checker,
        batch: &mut Batch<'_>,
        cache: &mut Option<&mut artifact::Cache>,
    ) -> Option<usize> {
        let base = s.fresh.get();
        let p = batch.program;
        let mut cursor = 0;
        let mut reused = 0;
        let mut intervals = BTreeMap::new();
        for Hit {
            source,
            start: at,
            delta,
        } in &self.hits
        {
            reused += check_range(s, batch, cache, cursor..*at);
            cursor = *at;
            if !s.report.errors.is_empty()
                || s.header_marks.as_ref()?.last().is_some_and(|m| m.1 != 0)
            {
                break;
            }
            let collect = s.collect_info;
            s.collect_info = false;
            let delta = *delta;
            for i in source.clone() {
                let item = &p.items[cursor];
                let start = old.marks[..i].last().map_or(base, |m| m.0);
                let end = old.marks[i].0;
                let here = s.fresh.get();
                let next = here.checked_add(end.checked_sub(start)?)?;
                if end > start {
                    intervals.insert(end, (start, here));
                }
                let id = |v: Id| {
                    if v <= base {
                        return Some(v);
                    }
                    let (_, &(lo, new)) = intervals.range(v..).next()?;
                    (v > lo).then_some(())?;
                    new.checked_add(v - lo)
                };
                for (&v, span) in old
                    .binders
                    .range((Bound::Excluded(start), Bound::Included(end)))
                {
                    let mut span = span.clone();
                    if let Some(loc) = &mut span {
                        relocate::shift(loc, delta)?;
                    }
                    s.dictionaries.binders.insert(id(v)?, span);
                }
                s.fresh.set(next);
                s.header_marks.as_mut()?.push((next, 0));
                s.dictionaries.enter(item, p);
                restore_item(s, item, &old.state, &old.globals, &old.proofs, |t| {
                    let mut copy = t.clone();
                    modules::renumber(&mut copy, &id)?;
                    Some(copy)
                })?;

                if let Some(editor) = &old.editor {
                    editor.install(s, i, delta, &self.links)?;
                }
                cursor += 1;
                reused += 1;
            }
            s.collect_info = collect;
        }
        Some(reused + check_range(s, batch, cache, cursor..p.items.len()))
    }
}

impl Editor {
    fn install(
        &self,
        s: &mut Checker,
        i: usize,
        delta: isize,
        links: &BTreeMap<(usize, usize), isize>,
    ) -> Option<()> {
        let (a, b) = self.marks[..i].last().copied().unwrap_or_default();
        let (x, y) = self.marks[i];
        for mut row in self.info[a..x].iter().cloned() {
            // Don't translate rendered fresh identities as text.
            if row
                .ty
                .as_bytes()
                .windows(2)
                .any(|p| matches!(p[0], b'?' | b'_') && p[1].is_ascii_digit())
            {
                return None;
            }
            let by = links
                .get(&(row.span.start, row.span.end))
                .copied()
                .unwrap_or(delta);
            relocate::shift(&mut row.span, by)?;
            if let Some(span) = &mut row.definition {
                let by = links.get(&(span.start, span.end)).copied().unwrap_or(delta);
                relocate::shift(span, by)?;
            }
            s.report.info.push(row);
        }
        if b != y {
            return None;
        }
        s.editor_marks
            .push((s.report.info.len(), s.report.configurations.len()));
        Some(())
    }
}
