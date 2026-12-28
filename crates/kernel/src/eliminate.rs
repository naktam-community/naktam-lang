use super::*;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Elimination {
    Fold,
    Rec,
    Induct,
    /// Private constant result Type. There is no motive argument.
    Family,
    /// Private fixed result Nat -> Type for a finite table of family results.
    FamilyTable,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Recursor {
    pub branches: Vec<(String, Vec<usize>)>,
    pub implicit: usize,
    pub indices: usize,
    pub kind: Elimination,
}
impl Recursor {
    pub fn parameters(&self) -> usize {
        self.implicit - usize::from(!self.kind.is_family())
    }
    /// Only the handler arguments may be delayed for branch selection.
    pub fn handlers(&self) -> std::ops::Range<usize> {
        self.implicit..self.implicit + self.branches.len()
    }
    /// Indices follow the last handler, before the value being eliminated.
    pub fn scrutinee(&self) -> usize {
        self.handlers().end + self.indices
    }
}
// Keep constructor positions in application order, including parameters
// and hidden indices. Only eliminator layouts count explicit positions.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Slot {
    Hidden,
    Plain,
    Child,
}
impl Slot {
    pub fn children(slots: &[Self]) -> Vec<usize> {
        slots
            .iter()
            .filter(|s| **s != Self::Hidden)
            .enumerate()
            .filter_map(|(i, s)| (*s == Self::Child).then_some(i))
            .collect()
    }
}

pub fn lambdas(vars: impl DoubleEndedIterator<Item = Term>, body: Term) -> Term {
    vars.rev().fold(body, |body, var| {
        let Local(id, name) = var else { unreachable!() };
        Lam(id, name, Box::new(body))
    })
}

impl Elimination {
    pub const ALL: [Self; 5] = [
        Self::Rec,
        Self::Induct,
        Self::Fold,
        Self::Family,
        Self::FamilyTable,
    ];

    pub fn is_family(self) -> bool {
        matches!(self, Self::Family | Self::FamilyTable)
    }

    pub fn name(self, n: &str) -> String {
        let prefix = match self {
            // The prelude's foldNat/foldList have different calling conventions.
            Self::Fold if matches!(n, "Nat" | "List") => "iter",
            Self::Fold => "fold",
            Self::Rec => "rec",
            Self::Induct => "induct",
            Self::FamilyTable => return format!("#familyTable.{n}"),
            Self::Family => return format!("#family.{n}"),
        };
        if let Some((namespace, base)) = n.rsplit_once('.') {
            format!("{namespace}.{prefix}{base}")
        } else {
            format!("{prefix}{n}")
        }
    }
}
impl<T: Normalize> Eliminate for T {}
pub trait Eliminate: Normalize {
    // A fold is a recursor with a constant motive. Keep *all* field slots
    // while constructing the handler, including hidden indices. Replace
    // recursive fields in place with the hypotheses appended by rec.
    fn fold_adapter(&self, family: &str, layout: &Recursor) -> Term {
        let fresh = || Local(self.id(), String::new());
        let vars = |n: usize| (0..n).map(|_| fresh()).collect::<Vec<_>>();
        let params = vars(layout.implicit - 1);
        let result = fresh();
        let handlers = vars(layout.branches.len());
        let values = vars(layout.indices + 1);
        let motive = lambdas(vars(values.len()).into_iter(), result.clone());
        let mut body = call(&Elimination::Rec.name(family), params.clone()).app(motive);
        for ((ctor, _), handler) in layout.branches.iter().zip(&handlers) {
            let slots = &self.lookup_constructor(ctor).unwrap()[params.len()..];
            let fields = vars(slots.len());
            let mut ih = vec![];
            let mut branch = handler.clone();
            for (slot, field) in slots.iter().zip(&fields) {
                branch = if *slot == Slot::Child {
                    let h = fresh();
                    ih.push(h.clone());
                    branch.app(h)
                } else {
                    branch.app(field.clone())
                };
            }
            body = body.app(lambdas(fields.into_iter().chain(ih), branch));
        }
        body = values.iter().cloned().fold(body, Term::app);
        lambdas(
            params
                .into_iter()
                .chain([result])
                .chain(handlers)
                .chain(values),
            body,
        )
    }

    fn reduce_recursor(
        &self,
        n: &str,
        rec: &Recursor,
        args: &[Term],
        value: &Term,
    ) -> Option<Term> {
        if rec.kind == Elimination::Fold {
            // Only the evaluator uses the fused layout. Conversion unfolds
            // the ordinary checked adapter, including at partial application.
            return None;
        }
        if args.len() != rec.scrutinee() {
            return None;
        }
        let (k, xs) = self.constructor(value, args.first())?;
        let index = rec.branches.iter().position(|b| b.0 == k)?;
        let slots = self.lookup_constructor(k)?;
        if xs.len() != slots.len() {
            return None;
        }
        // Beta-reduce literal handlers before forcing the hypotheses. An
        // IH returning a function (e.g. quotient's countdown worker) may
        // occur in several alternative arms; expanding its entire body
        // before choosing an arm would duplicate the recursion tree.
        let apply = |f: Term, x: Term| match f {
            Lam(id, _, body) => normalize::subst_owned(self, *body, id, &x),
            f => f.app(x),
        };
        let mut handler = args[rec.handlers()][index].clone();
        // Only indexed children need the constructor telescope. Keep later
        // fields bound so substitution cannot rewrite earlier arguments.
        let mut telescope = if rec.indices == 0 {
            None
        } else {
            Some(self.nf(self.global_type(k)?))
        };
        let mut ih = vec![];
        for (i, x) in xs.iter().enumerate() {
            let field = if let Some(ty) = telescope.take() {
                let Pi(_, id, _, domain, rest) = ty else {
                    return None;
                };
                telescope = Some(normalize::subst_owned(self, *rest, id, x));
                Some(domain)
            } else {
                None
            };
            if i < rec.parameters() {
                continue;
            }
            if slots[i] == Slot::Child {
                let mut sub = call(n, args[..rec.handlers().end].iter().cloned());
                if let Some(domain) = field {
                    for index in domain.named().1.iter().skip(rec.parameters()) {
                        sub = sub.app(index.clone());
                    }
                }
                ih.push(sub.app(x.clone()));
            }
            handler = apply(handler, x.clone());
        }
        if matches!(telescope, Some(Pi(..))) {
            return None;
        }
        Some(ih.into_iter().fold(handler, apply))
    }
}
