//! Versioned, bounded pre-erasure terms. No syntax, inference state, executable
//! binders or cached reductions. Variable length fields count bytes or children.
use super::*;

pub(super) const MAX_BYTES: usize = 32 << 20;
const MAX_DEPTH: usize = 256;
const MAX_NODES: usize = 1 << 20;

#[derive(Default)]
struct Writer {
    bytes: Vec<u8>,
    nodes: usize,
}

impl Writer {
    fn word(&mut self, n: u32) {
        self.bytes.extend_from_slice(&n.to_le_bytes());
    }
    fn size(&mut self, n: usize) -> Option<()> {
        self.word(n.try_into().ok()?);
        Some(())
    }
    fn blob(&mut self, bytes: &[u8]) -> Option<()> {
        self.size(bytes.len())?;
        (self.bytes.len() + bytes.len() <= MAX_BYTES).then_some(())?;
        self.bytes.extend_from_slice(bytes);
        Some(())
    }
    fn term(&mut self, t: &Term, depth: usize) -> Option<()> {
        self.nodes += 1;
        if depth >= MAX_DEPTH || self.nodes > MAX_NODES || self.bytes.len() >= MAX_BYTES {
            return None;
        }
        match t {
            Const(n) => {
                self.bytes.push(0);
                self.blob(n.as_bytes())?;
            }
            Local(i, n) | Lam(i, n, _) | Pi(_, i, n, ..) => {
                self.bytes.push(match t {
                    Local(..) => 1,
                    Lam(..) => 2,
                    Pi(Mode::Explicit, ..) => 3,
                    Pi(Mode::Implicit, ..) => 4,
                    Pi(Mode::Evidence, ..) => 5,
                    _ => unreachable!(),
                });
                self.word(*i);
                self.blob(n.as_bytes())?;
            }
            App(_, xs) => {
                self.bytes.push(6);
                self.size(xs.len())?;
            }
            List(xs) => {
                self.bytes.push(7);
                self.size(xs.len())?;
            }
            Ann(..) => self.bytes.push(8),
            Nat(n) => {
                self.bytes.push(9);
                self.blob(&n.to_bytes_le())?;
            }
            Text(s) => {
                self.bytes.push(10);
                self.blob(s.as_bytes())?;
            }
            Meta(_) | Certificate(_) | Case(..) => return None,
        }
        let mut result = Some(());
        t.children(|t| result = result.and_then(|_| self.term(t, depth + 1)));
        result
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    nodes: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (field, rest) = self.bytes.split_at_checked(n)?;
        self.bytes = rest;
        Some(field)
    }
    fn byte(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }
    fn flag(&mut self) -> Option<bool> {
        match self.byte()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }
    fn word(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn size(&mut self) -> Option<usize> {
        self.word()?.try_into().ok()
    }
    fn blob(&mut self) -> Option<&'a [u8]> {
        let len = self.size()?;
        self.take(len)
    }
    fn text(&mut self) -> Option<String> {
        Some(std::str::from_utf8(self.blob()?).ok()?.to_owned())
    }
    fn term(&mut self, depth: usize) -> Option<Term> {
        self.nodes += 1;
        if depth >= MAX_DEPTH || self.nodes > MAX_NODES {
            return None;
        }
        let tag = self.byte()?;
        Some(match tag {
            0 => Const(self.text()?),
            1 => Local(self.word()?, self.text()?),
            2 => Lam(self.word()?, self.text()?, Box::new(self.term(depth + 1)?)),
            3..=5 => {
                let mode = match tag {
                    3 => Mode::Explicit,
                    4 => Mode::Implicit,
                    _ => Mode::Evidence,
                };
                Pi(
                    mode,
                    self.word()?,
                    self.text()?,
                    Box::new(self.term(depth + 1)?),
                    Box::new(self.term(depth + 1)?),
                )
            }
            6 | 7 => {
                let len = self.size()?;
                if len > MAX_NODES - self.nodes || len > self.bytes.len() {
                    return None;
                }
                let head = if tag == 6 {
                    Some(std::sync::Arc::new(self.term(depth + 1)?))
                } else {
                    None
                };
                let mut xs = Vec::new();
                for _ in 0..len {
                    xs.push(self.term(depth + 1)?);
                }
                match head {
                    Some(f) => App(f, xs.into()),
                    None => List(xs),
                }
            }
            8 => Ann(
                Box::new(self.term(depth + 1)?),
                Box::new(self.term(depth + 1)?),
            ),
            9 => Nat(num_bigint::BigUint::from_bytes_le(self.blob()?)),
            10 => Text(self.text()?),
            _ => return None,
        })
    }
}

// The fresh-ID and cache counter before this segment come from the live
// elaborator, not from storage. A segment that warms a cache is ineligible.
pub(super) fn encode(s: &Checker, p: &Program, segment: &Segment) -> Option<Vec<u8>> {
    let marks = s.header_marks.as_ref()?;
    let mut first = segment.before;
    let lists = segment.lists;
    if marks[segment.range.end - 1].1 != lists {
        return None;
    }
    let mut w = Writer::default();
    w.word(first);
    w.size(lists)?;
    for i in segment.range.clone() {
        let item = &p.items[i];
        let end = marks[i].0;
        w.word(end);
        w.size(item.name_span.start)?;
        for (&id, span) in s.dictionaries.binders.range((
            std::ops::Bound::Excluded(first),
            std::ops::Bound::Included(end),
        )) {
            w.word(id);
            w.bytes.push(span.is_some() as u8);
            if let Some(span) = span {
                w.size(span.start)?;
                w.size(span.end)?;
            }
        }
        w.word(0);
        first = end;
        match &item.kind {
            ItemKind::Signature(n, _) => {
                w.bytes.push(s.proof_signatures.contains(n) as u8);
                w.term(s.signatures.get(n)?, 0)?;
            }
            ItemKind::Def(n, _) => {
                w.term(&s.globals.get(n)?.ty, 0)?;
                w.term(Bodies::new(&s.state).get(n)?, 0)?;
                if n == "main" {
                    w.bytes.push(s.entry.is_some() as u8);
                    if let Some(entry) = &s.entry {
                        w.term(entry, 0)?;
                    }
                }
            }
            ItemKind::Data(..) => return None,
        }
    }
    (w.bytes.len() <= MAX_BYTES).then_some(w.bytes)
}

// Finish decoding the entire segment before touching the live checker.
pub(super) fn decode(bytes: &[u8], p: &Program, segment: &Segment) -> Option<Vec<Row>> {
    let mut r = Reader { bytes, nodes: 0 };
    let mut first = segment.before;
    if r.word()? != first || r.size()? != segment.lists {
        return None;
    }
    let mut rows = Vec::new();
    for item in &p.items[segment.range.clone()] {
        let end = r.word()?;
        if end < first || end == Id::MAX {
            return None;
        }
        let shift = item.name_span.start.checked_signed_diff(r.size()?)?;
        let mut binders = Vec::new();
        let mut last = first;
        loop {
            let id = r.word()?;
            if id == 0 {
                break;
            }
            if id <= last || id > end || binders.len() >= MAX_NODES {
                return None;
            }
            last = id;
            let span = if r.flag()? {
                let mut span = r.size()?..r.size()?;
                if span.start > span.end {
                    return None;
                }
                relocate::shift(&mut span, shift)?;
                Some(span)
            } else {
                None
            };
            binders.push((id, span));
        }
        first = end;
        let proposal = match &item.kind {
            ItemKind::Signature(_, _) => Proposal::Signature {
                proof: r.flag()?,
                ty: r.term(0)?,
            },
            ItemKind::Def(n, _) => Proposal::Definition {
                ty: r.term(0)?,
                body: r.term(0)?,
                entry: if n == "main" && r.flag()? {
                    Some(r.term(0)?)
                } else {
                    None
                },
            },
            ItemKind::Data(..) => return None,
        };
        rows.push(Row {
            end,
            binders,
            proposal,
        });
    }
    r.bytes.is_empty().then_some(rows)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn round_trip_is_lossless_and_bounded() {
        let term = List(vec![
            c("head").app(Local(1, "arg".into())),
            Lam(3, "μ".into(), Box::new(c("v"))),
            Nat(num_bigint::BigUint::from(1u8) << 200usize),
            Text("\0a".into()).annotated(c("Text")),
            Pi(
                Mode::Evidence,
                1,
                "p".into(),
                Box::new(c("A")),
                Box::new(c("B")),
            ),
        ]);
        let mut w = Writer::default();
        w.term(&term, 0).unwrap();
        for end in 0..w.bytes.len() {
            assert!(
                Reader {
                    bytes: &w.bytes[..end],
                    nodes: 0
                }
                .term(0)
                .is_none()
            );
        }
        assert_eq!(
            Reader {
                bytes: &w.bytes,
                nodes: 0
            }
            .term(0),
            Some(term)
        );
        assert!(
            Reader {
                bytes: &[6, 255, 255, 255, 255],
                nodes: 0
            }
            .term(0)
            .is_none()
        );
        assert!(Writer::default().term(&Meta(1), 0).is_none());
    }
}
