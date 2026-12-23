//! Ordinary terms for the checked products in `product.nk`. These helpers
//! build constructor applications, not new typing or conversion rules.
use crate::term::{Fields, Term, Term::*, c, call};

pub const GADT_ROW: &str = "#product.Row";
const SLOT_PREFIX: &str = "#input:";

/// Keep slot names independent of user labels (which can contain dots and
/// other punctuation). The index is the original manifest position, not the
/// position after sorting the fields of a product.
pub fn input_slot(index: usize) -> String {
    format!("{SLOT_PREFIX}{index}")
}

/// Only mixed inputs use this calling convention. Pair each original key
/// with its own slot before following the canonical product layout.
pub fn input_argument(keys: &[String], ty: Term) -> Option<Term> {
    let fields = keys
        .iter()
        .enumerate()
        .map(|(i, k)| (k.clone(), Const(input_slot(i))))
        .collect();
    Some(pack(ty, fields)?.0)
}

/// Both indices come from the same sorted fields. Split wide rows to keep
/// constructor depth bounded without copying a long suffix at each cell.
pub fn row_type(fields: Fields, proof: impl Fn(&Term) -> bool) -> Term {
    let keys = List(fields.keys().cloned().map(Text).collect());
    call(
        GADT_ROW,
        [
            keys,
            product_layout(&fields.into_iter().collect::<Vec<_>>(), &proof),
        ],
    )
}

fn product_layout(fields: &[(String, Term)], proof: &impl Fn(&Term) -> bool) -> Term {
    const BLOCK: usize = 8;
    if fields.len() > BLOCK {
        let (l, r) = fields.split_at(fields.len() / 2);
        return call(
            "#product.Fork",
            [product_layout(l, proof), product_layout(r, proof)],
        );
    }
    fields
        .iter()
        .rev()
        .fold(c("#product.End"), |rest, (key, ty)| {
            let cell = if proof(ty) {
                "#product.Fact"
            } else {
                "#product.Cell"
            };
            call(cell, [Text(key.clone()), ty.clone(), rest])
        })
}

// Follow the actual layout rather than re-sorting it: override must
// preserve even a noncanonical layout constructed by the library.
pub fn pack(ty: Term, mut fields: Fields) -> Option<(Term, Term)> {
    fn cells(layout: &Term, fields: &mut Fields) -> Option<Term> {
        match layout.named() {
            ("#product.End", []) => Some(c("#product.Nil")),
            ("#product.Fork", [l, r]) => Some(call(
                "#product.Join",
                [l.clone(), r.clone(), cells(l, fields)?, cells(r, fields)?],
            )),
            (name @ ("#product.Cell" | "#product.Fact"), [Text(key), ty, rest]) => {
                let ctor = if name == "#product.Cell" {
                    "#product.Cons"
                } else {
                    "#product.Prove"
                };
                Some(call(
                    ctor,
                    [
                        Text(key.clone()),
                        ty.clone(),
                        rest.clone(),
                        fields.remove(key)?,
                        cells(rest, fields)?,
                    ],
                ))
            }
            _ => None,
        }
    }
    let (GADT_ROW, [keys, layout]) = ty.named() else {
        return None;
    };
    let cells = cells(layout, &mut fields)?;
    let value = call("#product.Wrap", [keys.clone(), layout.clone(), cells]);
    fields.is_empty().then_some((value, ty))
}
