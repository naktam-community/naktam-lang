//! Project the frontend's declaration stream and proposed terms onto the
//! replay interface. No expressions, pattern trees, solver data or roles.
use super::*;
use naktam_kernel::{Declaration, Header, Kernel, Submission};

impl Checker {
    pub(super) fn submission<'a>(&'a self, program: &'a Program) -> Submission<'a> {
        Self::submission_from(program, &self.state, self.globals.iter())
    }
    // A completed proposal needs no mutable elaborator or solver for replay.
    pub(super) fn submission_from<'a>(
        program: &'a Program,
        state: &'a State,
        globals: impl Iterator<Item = (&'a String, &'a Binding)>,
    ) -> Submission<'a> {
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
            types: globals.map(|(n, b)| (n.as_str(), &b.ty)).collect(),
            signatures: &state.signatures,
            defs: &state.defs,
            recursors: &state.recursors,
            entry: state.entry.as_ref(),
        }
    }
    pub(super) fn kernel(&self) -> Kernel {
        Self::kernel_from(&self.state, self.globals.iter())
    }
    pub(super) fn kernel_from<'a>(
        state: &State,
        globals: impl Iterator<Item = (&'a String, &'a Binding)>,
    ) -> Kernel {
        Kernel::new(
            state,
            globals
                .map(|(name, b)| (name.clone(), b.ty.clone()))
                .collect(),
        )
    }
    pub(super) fn lowering_candidate(&self, body: &Term, ty: &Term) -> bool {
        #[cfg(test)]
        return self.globals.candidate(&self.state, body, ty);
        #[cfg(not(test))]
        self.kernel().candidate(body, ty)
    }
}
