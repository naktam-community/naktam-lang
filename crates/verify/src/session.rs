//! One successful, untrusted elaboration checkpoint per session. Only a
//! matching prefix or a dependency-closed set of imports can be restored.
//! An opaque kernel session owns its own admission log. Failed edits replace neither checkpoint.
use super::*;
mod artifact;
mod graph;
pub(crate) mod relocate;

// Shared with the more aggressive read-tracking experiment. Rebuild bindings
// in declaration order: a signature alone must not introduce a global.
pub(crate) fn restore_item(
    s: &mut Checker,
    item: &Item,
    state: &State,
    globals: &Globals,
    proofs: &BTreeSet<String>,
    term: impl Fn(&Term) -> Option<Term>,
) -> Option<()> {
    let install = |s: &mut Checker, name: &str, span: Option<Span>| {
        s.global(name, term(&globals.get(name)?.ty)?, span);
        if let Some(body) = Bodies::new(state).get(name) {
            s.define(name.into(), term(body)?);
        }
        Some(())
    };
    match &item.kind {
        ItemKind::Signature(name, _) => {
            s.signatures
                .insert(name.clone(), term(&state.signatures[name])?);
            if proofs.contains(name) {
                s.proof_signatures.insert(name.clone());
            }
        }
        ItemKind::Def(name, _) => {
            install(s, name, Some(item.name_span.clone()))?;
            if let Some(ty) = s.state.signatures.get(name) {
                s.dictionaries
                    .register(&s.globals[name], ty, Bodies::new(&s.state), false);
            }
            if name == "main"
                && let Some(entry) = &state.entry
            {
                s.entry = Some(term(entry)?);
            }
        }
        ItemKind::Data(name, params, ctors) => {
            if !s.families.contains_key(name) {
                s.dictionaries.inductives.insert(name.clone(), params.len());
            }
            install(s, name, Some(item.name_span.clone()))?;
            s.families
                .insert(name.clone(), state.families[name].clone());
            for (ctor, ty) in ctors {
                install(s, ctor, ty.binding.clone())?;
                s.constructors
                    .insert(ctor.clone(), state.constructors[ctor].clone());
            }
            for kind in Elimination::ALL {
                let k = kind.name(name);
                if let Some(layout) = state.recursors.get(&k)
                    && !s.recursors.contains_key(&k)
                {
                    install(s, &k, Some(item.name_span.clone()))?;
                    s.recursors.insert(k, layout.clone());
                }
            }
        }
    }
    Some(())
}

struct Checkpoint {
    source: Program,
    state: State,
    globals: Globals,
    proofs: BTreeSet<String>,
    binders: BTreeMap<Id, Option<Span>>,
    marks: Vec<(Id, usize)>,
    origins: [BTreeMap<String, usize>; 2],
    simplified: BTreeMap<String, Term>,
    editor: Option<Editor>,
}

struct Editor {
    marks: Vec<(usize, usize)>,
    info: InfoRows,
    signature_rows: Vec<usize>,
    configurations: Vec<(Span, BTreeMap<String, String>)>,
}

impl Editor {
    // Header marks exclude exports. Signature links may point past the
    // restored range, so unlink them before translating the copied rows.
    fn append_rows<'a>(
        &self,
        target: &'a mut Vec<Info>,
        range: std::ops::Range<usize>,
    ) -> &'a mut [Info] {
        let base = target.len();
        target.extend_from_slice(&self.info[range.clone()]);
        let rows = &mut target[base..];
        // finish_info records indices in report order. On a graph join,
        // the source and destination headers need not be in the same order.
        let first = self.signature_rows.partition_point(|&i| i < range.start);
        for &index in &self.signature_rows[first..] {
            if index >= range.end {
                break;
            }
            rows[index - range.start].definition = None;
        }
        rows
    }
}

/// An in-process proposal cache, not a cache of successful judgments.
#[derive(Default)]
pub struct CheckSession {
    last: Option<Checkpoint>,
    reused: usize,
    artifacts: Option<artifact::Cache>,
    replay: Option<naktam_kernel::ReplaySession>,
    kernel_reused: usize,
}

fn check_range(
    s: &mut Checker,
    batch: &mut Batch<'_>,
    cache: &mut Option<&mut artifact::Cache>,
    range: std::ops::Range<usize>,
) -> usize {
    if range.is_empty() {
        return 0;
    }
    if let Some(cache) = cache {
        cache.elaborate(s, batch, range)
    } else {
        s.elaborate_range(batch, range);
        0
    }
}

impl CheckSession {
    /// Enable explicit local compiled proposals for ordinary verification.
    /// Editor analysis and explanation traces never read or write artifacts.
    pub fn persistent() -> anyhow::Result<Self> {
        Ok(Self {
            artifacts: Some(artifact::Cache::open()?),
            ..Self::default()
        })
    }
    /// Number of linked headers restored in the most recent invocation.
    pub fn reused_headers(&self) -> usize {
        self.reused
    }

    pub fn reinstated_headers(&self) -> usize {
        self.kernel_reused
    }

    pub(super) fn reset_reuse(&mut self) {
        self.reused = 0;
        self.kernel_reused = 0;
    }

    pub(super) fn recheck<T>(
        &mut self,
        seed: naktam_kernel::Kernel,
        p: &Program,
        submission: &naktam_kernel::Submission<'_>,
        resume: fn(&mut ReplaySession, &Submission<'_>, usize) -> Result<T>,
    ) -> Result<T> {
        // A hint only narrows eligibility. Independent replay compares the
        // actual proposals, not source identities or elaborator hit counts.
        let imports = p
            .items
            .iter()
            .take_while(|item| {
                let (ItemKind::Def(n, _) | ItemKind::Signature(n, _) | ItemKind::Data(n, ..)) =
                    &item.kind;
                !dictionary::namespace(n).is_empty()
            })
            .count();
        let replay = self
            .replay
            .get_or_insert_with(|| naktam_kernel::ReplaySession::new(seed));
        let output = resume(replay, submission, imports)?;
        self.kernel_reused = replay.reused_headers();
        Ok(output)
    }

    pub fn analyze(&mut self, p: &Program) -> Analysis {
        Checker::validate(p, true, VerifyOptions::default(), Some(self)).0
    }

    pub fn verify(&mut self, program: Program, options: VerifyOptions) -> anyhow::Result<Verified> {
        verify_using(program, options, Some(self))
    }

    pub(super) fn elaborate(&mut self, s: &mut Checker, p: &Program) {
        s.header_marks = Some(Vec::with_capacity(p.items.len()));
        self.reset_reuse();
        let mut cache = self.artifacts.as_mut().filter(|_| !s.collect_info);
        if let Some(c) = &mut cache {
            c.prepare(p);
        }
        let mut batch = Batch::new(p);
        if let Some(old) = &self.last
            && old.source.keys == p.keys
            && old.source.stores == p.stores
            && old.editor.is_some() == s.collect_info
        {
            let collect = s.collect_info;
            let restored = if let Some(plan) = graph::Plan::new(old, p) {
                plan.restore(old, s, &mut batch, &mut cache)
            } else {
                old.restore(s, p)
                    .map(|n| n + check_range(s, &mut batch, &mut cache, n..p.items.len()))
            };
            if let Some(n) = restored {
                self.reused = n;
                s.finish_info(p);
                return;
            }
            // Failed translation: discard every tentative proposal, editor
            // row, diagnostic, failed signature and pending disk publication.
            let mut fresh = PRELUDE.with(Checker::prelude_context);
            fresh.builtin = false;
            fresh.collect_info = collect;
            fresh.verbose_diagnostics = s.verbose_diagnostics;
            fresh.header_marks = Some(Vec::with_capacity(p.items.len()));
            *s = fresh;
            batch = Batch::new(p);
            if let Some(c) = &mut cache {
                c.prepare(p);
            }
        }
        self.reused = check_range(s, &mut batch, &mut cache, 0..p.items.len());
        s.finish_info(p);
    }

    pub(super) fn save(&mut self, p: &Program, s: Checker, report: &Analysis) {
        if !s.collect_info
            && let Some(cache) = &mut self.artifacts
        {
            cache.publish(&s, p);
        }
        let editor = s.collect_info.then(|| Editor {
            marks: s.editor_marks,
            info: report.info.clone(),
            signature_rows: s.signature_rows,
            configurations: report.configurations.clone(),
        });
        self.last = Some(Checkpoint {
            source: p.clone(),
            state: s.state,
            globals: s.globals,
            proofs: s.proof_signatures,
            binders: s.dictionaries.binders,
            marks: s.header_marks.unwrap(),
            origins: s.list_origins,
            simplified: s.simplified_text_lists.into_inner(),
            editor,
        });
    }
}

impl Checkpoint {
    fn restore(&self, s: &mut Checker, p: &Program) -> Option<usize> {
        let mut count = 0;
        let mut offset = 0;
        let collect = s.collect_info;
        s.collect_info = false;
        for (i, (before, item)) in self.source.items.iter().zip(&p.items).enumerate() {
            let (ItemKind::Def(n, _) | ItemKind::Signature(n, _) | ItemKind::Data(n, ..)) =
                &item.kind;
            let ns = dictionary::namespace(n);
            if self.source.dictionary_imports.get(ns) != p.dictionary_imports.get(ns) {
                break;
            }
            let Some(delta) = relocate::offset(before, item) else {
                break;
            };
            // An editor reference may cross a file boundary. Require a single
            // translation for the entire restored editor region.
            if collect && i != 0 && delta != offset {
                break;
            }
            offset = delta;
            let (end, lists) = self.marks[i];
            for (&id, span) in self.binders.range((
                std::ops::Bound::Excluded(s.fresh.get()),
                std::ops::Bound::Included(end),
            )) {
                let mut span = span.clone();
                if let Some(loc) = &mut span {
                    relocate::shift(loc, delta)?;
                }
                s.dictionaries.binders.insert(id, span);
            }
            s.fresh.set(end);
            s.header_marks.as_mut()?.push((end, lists));
            s.dictionaries.enter(item, p);
            restore_item(s, item, &self.state, &self.globals, &self.proofs, |t| {
                Some(t.clone())
            })?;
            count += 1;
        }
        s.collect_info = collect;
        if count == 0 {
            return Some(0);
        }
        // A later warm literal can alter which reductions fit the budget.
        let lists = self.state.text_lists.borrow();
        for (mode, (source, target)) in [
            (&*lists, s.state.text_lists.get_mut()),
            (&self.simplified, s.simplified_text_lists.get_mut()),
        ]
        .into_iter()
        .enumerate()
        {
            for (key, &first) in &self.origins[mode] {
                if first < count {
                    target.insert(key.clone(), source.get(key)?.clone());
                    s.list_origins[mode].insert(key.clone(), first);
                }
            }
        }
        if let Some(editor) = &self.editor {
            let (infos, configs) = editor.marks[count - 1];
            s.editor_marks.extend_from_slice(&editor.marks[..count]);
            s.report
                .configurations
                .extend_from_slice(&editor.configurations[..configs]);
            for row in editor.append_rows(&mut s.report.info, 0..infos) {
                relocate::shift(&mut row.span, offset)?;
                if let Some(span) = &mut row.definition {
                    relocate::shift(span, offset)?;
                }
            }
            for (span, _) in &mut s.report.configurations {
                relocate::shift(span, offset)?;
            }
        }
        Some(count)
    }
}

#[cfg(test)]
mod tests;
