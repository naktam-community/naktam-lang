//! Project the frontend's declaration stream and proposed terms onto the
//! replay interface. No expressions, pattern trees, solver data or roles.
use super::*;

pub(super) enum Declaration<'a> {
    Signature(&'a String),
    Def(&'a String),
    Data(&'a String, usize, Vec<&'a String>),
}
pub(super) struct Header<'a> {
    pub name_span: Span,
    pub kind: Declaration<'a>,
}
pub(super) struct Submission<'a> {
    pub headers: Vec<Header<'a>>,
    pub keys: &'a [String],
    pub stores: &'a Stores,
    pub types: BTreeMap<&'a str, &'a Term>,
    pub signatures: &'a BTreeMap<String, Term>,
    pub defs: &'a BTreeMap<String, Term>,
    pub recursors: &'a BTreeMap<String, Recursor>,
    pub entry: Option<&'a Term>,
}

impl Checker {
    pub(super) fn submission<'a>(&'a self, program: &'a Program) -> Submission<'a> {
        let headers = program
            .items
            .iter()
            .map(|item| Header {
                name_span: item.name_span.clone(),
                kind: match &item.kind {
                    ItemKind::Signature(n, _) => Declaration::Signature(n),
                    ItemKind::Def(n, _) => Declaration::Def(n),
                    ItemKind::Data(n, params, ctors) => {
                        Declaration::Data(n, params.len(), ctors.iter().map(|(k, _)| k).collect())
                    }
                },
            })
            .collect();
        Submission {
            headers,
            keys: &program.keys,
            stores: &program.stores,
            types: self
                .globals
                .iter()
                .map(|(n, b)| (n.as_str(), &b.ty))
                .collect(),
            signatures: &self.signatures,
            defs: &self.defs,
            recursors: &self.recursors,
            entry: self.entry.as_ref(),
        }
    }
    pub(super) fn kernel(&self) -> kernel::Kernel {
        kernel::Kernel::new(kernel::Environment {
            state: self.state.snapshot(),
            globals: self
                .globals
                .iter()
                .map(|(name, b)| (name.clone(), b.ty.clone()))
                .collect(),
        })
    }
}
