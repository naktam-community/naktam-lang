//! Opt-in local compiled proposals. The current program supplies every header;
//! no deserialized value ever becomes a replay seed. See docs/ARTIFACTS.md.
use super::*;
use sha2::{Digest, Sha256};
use std::{
    hash::{Hash, Hasher},
    ops::Range,
};
mod codec;
mod storage;

pub(super) struct Cache {
    store: storage::Store,
    pending: Vec<Segment>,
    ranges: std::collections::VecDeque<(Range<usize>, String)>,
}

struct Segment {
    range: Range<usize>,
    key: String,
    before: Id,
    lists: usize,
}

struct Row {
    end: Id,
    binders: Vec<(Id, Option<Span>)>,
    proposal: Proposal,
}

enum Proposal {
    Signature {
        proof: bool,
        ty: Term,
    },
    Definition {
        ty: Term,
        body: Term,
        entry: Option<Term>,
    },
}

// Hash the structured linked syntax, not display text. Frame each write; the
// byte representation need only be stable for this exact compiler binary.
struct Prefix(Sha256);
impl Hasher for Prefix {
    fn write(&mut self, bytes: &[u8]) {
        self.0.update(bytes.len().to_le_bytes());
        self.0.update(bytes);
    }
    fn finish(&self) -> u64 {
        unreachable!("use the full digest")
    }
}

fn owner(item: &Item) -> &str {
    let (ItemKind::Def(n, _) | ItemKind::Signature(n, _) | ItemKind::Data(n, ..)) = &item.kind;
    dictionary::namespace(n)
}

fn segments(p: &Program, compiler: [u8; 32]) -> Vec<(Range<usize>, String)> {
    let mut prefix = Prefix(
        Sha256::new()
            .chain_update(b"naktam-proposal-v1")
            .chain_update(compiler),
    );
    (&p.keys, &p.stores).hash(&mut prefix);
    let mut ranges = Vec::new();
    let mut start = 0;
    for group in p.items.chunk_by(|a, b| {
        owner(a) == owner(b)
            && !matches!(a.kind, ItemKind::Data(..))
            && !matches!(b.kind, ItemKind::Data(..))
    }) {
        let ns = owner(&group[0]);
        (ns, p.dictionary_imports.get(ns)).hash(&mut prefix);
        // Keep the entry granular so an edit near its end does not lose all
        // previous work. Larger imported modules get bounded artifact sizes.
        for chunk in group.chunks(if ns.is_empty() { 2 } else { 32 }) {
            chunk.len().hash(&mut prefix);
            for item in chunk {
                let mut moved = item.clone();
                let normalized = (i32::MAX as usize)
                    .checked_signed_diff(item.name_span.start)
                    .and_then(|d| relocate::translate(&mut moved, d))
                    .is_some();
                normalized.hash(&mut prefix);
                if normalized {
                    moved.hash(&mut prefix);
                } else {
                    item.hash(&mut prefix);
                }
            }
            let end = start + chunk.len();
            if !matches!(chunk[0].kind, ItemKind::Data(..)) {
                ranges.push((start..end, format!("{:x}", prefix.0.clone().finalize())));
            }
            start = end;
        }
    }
    ranges
}

impl Cache {
    pub fn open() -> anyhow::Result<Self> {
        Ok(Self {
            store: storage::Store::open()?,
            pending: Vec::new(),
            ranges: Default::default(),
        })
    }

    pub fn prepare(&mut self, p: &Program) {
        self.pending.clear();
        self.ranges = segments(p, self.store.compiler).into();
    }

    pub fn elaborate(
        &mut self,
        s: &mut Checker,
        batch: &mut Batch<'_>,
        span: Range<usize>,
    ) -> usize {
        let p = batch.program;
        let mut cursor = span.start;
        let mut reused = 0;
        while self.ranges.front().is_some_and(|(r, _)| r.start < span.end) {
            let (range, key) = self.ranges.pop_front().unwrap();
            if range.start < cursor || range.end > span.end {
                continue;
            }
            // Always regenerate data and elaborator-specific family layouts.
            s.elaborate_range(batch, cursor..range.start);
            cursor = range.start;
            if !s.report.errors.is_empty() {
                break;
            }
            let segment = Segment {
                range,
                key,
                before: s.fresh.get(),
                lists: s.header_marks.as_ref().unwrap().last().map_or(0, |m| m.1),
            };
            let rows = {
                let _time = timings::phase("artifact-read");
                self.store
                    .load(&segment.key)
                    .and_then(|b| codec::decode(&b, p, &segment))
            };
            cursor = segment.range.end;
            if let Some(rows) = rows {
                reused += rows.len();
                for (item, row) in p.items[segment.range.clone()].iter().zip(rows) {
                    row.install(s, p, item, segment.lists);
                }
            } else {
                s.elaborate_range(batch, segment.range.clone());
                self.pending.push(segment);
            }
        }
        s.elaborate_range(batch, cursor..span.end);
        reused
    }

    pub fn publish(&mut self, s: &Checker, p: &Program) {
        let _time = timings::phase("artifact-write");
        for segment in self.pending.drain(..) {
            if let Some(data) = codec::encode(s, p, &segment) {
                // Storage failures must not turn a valid proof into a rejection.
                let _ = self.store.save(&segment.key, &data);
            }
        }
    }
}

impl Row {
    fn install(self, s: &mut Checker, p: &Program, item: &Item, lists: usize) {
        s.dictionaries.enter(item, p);
        s.dictionaries.binders.extend(self.binders);
        s.fresh.set(self.end);
        s.header_marks.as_mut().unwrap().push((self.end, lists));
        match (&item.kind, self.proposal) {
            (ItemKind::Signature(name, _), Proposal::Signature { proof, ty }) => {
                let _clock = timings::header("artifact", timings::SIGNATURE, name);
                if proof {
                    s.proof_signatures.insert(name.clone());
                }
                s.signatures.insert(name.clone(), ty);
            }
            (ItemKind::Def(name, _), Proposal::Definition { ty, body, entry }) => {
                let _clock = timings::header("artifact", timings::DEFINITION, name);
                s.global(name, ty, Some(item.name_span.clone()));
                s.define(name.clone(), body);
                if let Some(ty) = s.state.signatures.get(name) {
                    s.dictionaries
                        .register(&s.globals[name], ty, Bodies::new(&s.state), false);
                }
                if name == "main" {
                    s.entry = entry;
                }
            }
            _ => unreachable!("proposal kind follows the current linked header"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn compiler_shape_visibility_and_body_changes_invalidate_their_suffix() {
        let p = bundled("x : Nat\nx = 1\ny : Nat\ny = x").unwrap();
        let keys = |p: &Program| segments(p, [5; 32]);
        let original = keys(&p);
        assert_eq!(original.len(), 2);
        assert_ne!(original[0], segments(&p, [6; 32])[0]);
        let mut moved = p.clone();
        for item in &mut moved.items {
            relocate::translate(item, 8).unwrap();
        }
        assert_eq!(original, keys(&moved));
        let other = bundled("x : Nat\nx = 2\ny : Nat\ny = x").unwrap();
        assert_ne!(original[1], keys(&other)[1]);
        moved
            .dictionary_imports
            .entry(String::new())
            .or_default()
            .insert("Other.instance".into());
        assert_ne!(original[0], keys(&moved)[0]);
        let mut changed = p.clone();
        changed.keys.push("tool".into());
        let drv = keys(&changed);
        assert_ne!(original[0], drv[0]);
        changed.stores.insert(
            "tool".into(),
            naktam_core::StoreInput::Selected("dev".into()),
        );
        assert_ne!(drv[0], keys(&changed)[0]);
    }

    #[test]
    fn a_decoded_proposal_is_not_admitted_evidence() {
        let p = bundled("proof : 1 === 1\nproof = Refl").unwrap();
        let mut cold = PRELUDE.with(Checker::prelude_context);
        let segment = Segment {
            range: 0..2,
            before: cold.fresh.get(),
            lists: 0,
            key: String::new(),
        };
        cold.builtin = false;
        cold.header_marks = Some(vec![]);
        cold.elaborate(&p);
        assert!(cold.report.errors.is_empty());
        let bytes = codec::encode(&cold, &p, &segment).unwrap();
        for corrupt in [false, true] {
            let mut rows = codec::decode(&bytes, &p, &segment).unwrap();
            if corrupt {
                let Proposal::Definition { body, .. } = &mut rows[1].proposal else {
                    panic!()
                };
                *body = Nat(1u32.into());
            }
            let mut s = PRELUDE.with(Checker::prelude_context);
            s.builtin = false;
            s.header_marks = Some(vec![]);
            for (item, row) in p.items.iter().zip(rows) {
                row.install(&mut s, &p, item, 0);
            }
            let result = PRELUDE.with(Checker::kernel).recheck(&s.submission(&p));
            assert_eq!(result.is_err(), corrupt);
        }
    }
}
