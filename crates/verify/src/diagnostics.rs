use super::*;
use std::fmt::{self, Write};

#[derive(Debug)]
pub(super) struct Errors(pub Vec<Diagnostic>);
impl fmt::Display for Errors {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for d in &self.0 {
            writeln!(f, "{d}")?
        }
        Ok(())
    }
}
impl std::error::Error for Errors {}

/// Shared by the CLI and language server, including front-end errors.
pub fn diagnostics(error: anyhow::Error) -> Vec<Diagnostic> {
    match error.downcast::<Errors>() {
        Ok(errors) => errors.0,
        Err(err) => vec![
            err.downcast::<Diagnostic>()
                .unwrap_or_else(|e| Diagnostic::new(None, format!("{e:#}"))),
        ],
    }
}

// Keep a separate allowance for each operand so a wide expected type cannot
// hide the actual type, the field path or the failed implicit constraint.
struct Preview(String);
impl Write for Preview {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let remaining = 768 - self.0.len();
        if s.len() > remaining {
            self.0.push_str(&s[..s.floor_char_boundary(remaining)]);
            return Err(fmt::Error);
        }
        self.0.push_str(s);
        Ok(())
    }
}

impl Checker {
    pub(super) fn diagnostic_term(&self, term: &Term) -> String {
        if self.verbose_diagnostics {
            return term.to_string();
        }
        if let (records::GADT_ROW, [List(keys), _]) = term.named()
            && keys.len() > 16
        {
            return format!("{{ … {} fields … }} [check --verbose]", keys.len());
        }
        let mut preview = Preview(String::new());
        if write!(preview, "{term}").is_err() {
            preview.0.push_str("… [check --verbose]");
        }
        preview.0
    }

    pub(super) fn implicit_details(&self, terms: &[&Term]) -> String {
        fn gather(env: &Checker, term: &Term, ids: &mut BTreeSet<Id>) {
            if !env.verbose_diagnostics && ids.len() >= 4 {
                return;
            }
            if let Meta(id) = term
                && env.implicit_origins.contains_key(id)
            {
                ids.insert(*id);
            }
            term.children(|child| gather(env, child, ids));
        }
        let mut ids = BTreeSet::new();
        for term in terms {
            gather(self, term, &mut ids);
        }
        let mut details = String::new();
        for id in ids {
            let (name, ty) = &self.implicit_origins[&id];
            let ty = self.diagnostic_term(&self.zonk(ty));
            let _ = write!(
                details,
                "\nCannot infer hidden argument `{name} : {ty}` (?{id})."
            );
        }
        if !details.is_empty() {
            details.push_str(" Supply @{...} explicitly or add a type annotation.");
        }
        details
    }

    pub(super) fn mismatch(&self, e: &Expr, expected: &Term, actual: &Term) -> Diagnostic {
        let (left, right) = (self.zonk(expected), self.zonk(actual));
        let (want, got) = (self.nf(&left), self.nf(&right));
        let show = |t| self.diagnostic_term(t);
        let mut message = if let (("=", [a, ..]), ("=", [b, ..])) = (want.named(), got.named())
            && !self.defeq(a, b)
        {
            format!(
                "Type mismatch: expected equality over ({}), found equality over ({})",
                show(a),
                show(b)
            )
        } else {
            format!(
                "Type mismatch: expected {}, found {}",
                show(&left),
                show(&right)
            )
        };
        // The normalizer does not export its fuel counter. Only diagnose a
        // limit when a second pass demonstrably makes more progress. This
        // is after unification failed; never accept the second pass as proof.
        let limited =
            (want != left && self.nf(&want) != want) || (got != right && self.nf(&got) != got);
        if limited {
            message.push_str("\nReduction limit: the types did not finish unfolding in one pass.");
        }
        let mut error = self.error(e, message);
        let diff = if limited {
            None
        } else {
            self.difference(&want, &got, String::new(), 0, &mut error)
        };
        let message = &mut error.message;
        if let Some(diff) = &diff {
            let _ = write!(message, "\nFirst difference at {diff}");
        }
        if want != left || got != right {
            let (expanded, found) = (show(&want), show(&got));
            // Short expansions can carry important context, e.g. which
            // executable or header a package interface actually requires.
            if self.verbose_diagnostics || diff.is_none() || expanded.len() + found.len() <= 512 {
                let _ = write!(
                    message,
                    "\nAfter reduction: expected {expanded}, found {found}"
                );
            }
        }
        message.push_str(&self.implicit_details(&[&left, &right]));
        error
    }

    // Walk converted structure only for reporting. Never feed these
    // comparisons back to unification, or expose internal row layout paths.
    fn difference(
        &self,
        a: &Term,
        b: &Term,
        path: String,
        depth: usize,
        error: &mut Diagnostic,
    ) -> Option<String> {
        if depth < 12 {
            match (a, b) {
                _ if a.named().0 == records::GADT_ROW && b.named().0 == records::GADT_ROW => {
                    if let ([List(xs), left], [List(ys), right]) = (a.named().1, b.named().1) {
                        for key in xs {
                            let Text(k) = key else { continue };
                            let x = left.product_field(k)?;
                            let Some(y) = right.product_field(k) else {
                                return Some(format!("{path}.{k}: missing field"));
                            };
                            if x != y && !self.defeq(x, y) {
                                return self.difference(
                                    x,
                                    y,
                                    format!("{path}.{k}"),
                                    depth + 1,
                                    error,
                                );
                            }
                        }
                        for key in ys {
                            if let Text(k) = key
                                && left.product_field(k).is_none()
                            {
                                return Some(format!("{path}.{k}: unexpected field"));
                            }
                        }
                    }
                }
                (App(f, xs), App(g, ys)) if f == g && xs.len() == ys.len() => {
                    // A record can itself be an index. Count the named field,
                    // not each intermediate cell and fork, against the depth
                    // limit. Keep structural reporting for different layouts.
                    if let Some(left) = a.product_values()
                        && let Some(right) = b.product_values()
                        && xs[0] == ys[0]
                        && self.defeq(&xs[1], &ys[1])
                    {
                        for ((key, x), (_, y)) in left.into_iter().zip(right) {
                            if x != y && !self.defeq(x, y) {
                                return self.difference(
                                    x,
                                    y,
                                    format!("{path}.{key}"),
                                    depth + 1,
                                    error,
                                );
                            }
                        }
                    }
                    for (i, (x, y)) in xs.iter().zip(ys).enumerate() {
                        if x != y && !self.defeq(x, y) {
                            let part = match (a.named().0, i) {
                                ("=", 0) => "carrier".into(),
                                ("=", 1) => "left endpoint".into(),
                                ("=", 2) => "right endpoint".into(),
                                _ => format!("argument {}", i + 1),
                            };
                            return self.difference(
                                x,
                                y,
                                format!("{path}.{part}"),
                                depth + 1,
                                error,
                            );
                        }
                    }
                }
                (Lam(i, n, x), Lam(j, _, y)) => {
                    // A projection can be suspended under a reader callback.
                    // Compare its body with the same local on both sides.
                    let rigid = Local(self.id(), if n.is_empty() { "x".into() } else { n.clone() });
                    let (x, y) = (self.subst(x, *i, &rigid), self.subst(y, *j, &rigid));
                    if !self.defeq(&x, &y) {
                        return self.difference(&x, &y, format!("{path}.body"), depth + 1, error);
                    }
                }
                (Pi(m, i, n, x, u), Pi(k, j, _, y, v)) if m == k => {
                    if !self.defeq(x, y) {
                        return self.difference(x, y, format!("{path}.domain"), depth + 1, error);
                    }
                    let rigid = Local(self.id(), if n.is_empty() { "x".into() } else { n.clone() });
                    let (u, v) = (self.subst(u, *i, &rigid), self.subst(v, *j, &rigid));
                    return self.difference(&u, &v, format!("{path}.result"), depth + 1, error);
                }
                (Local(i, x), Local(j, y)) if x == y && i != j => {
                    return Some(format!("{path} `{x}`: distinct binders with the same name"));
                }
                _ => (),
            }
        }
        // A difference at the root has no field path but still has two
        // heads. Capture the actual constants, never names in printed terms.
        let (expected, found) = (a.named().0, b.named().0);
        if expected != found && expected.contains('.') && found.contains('.') {
            error.conflicting_globals = Some(Box::new([expected.to_owned(), found.to_owned()]));
        }
        (!path.is_empty()).then(|| {
            format!(
                "{path}: expected {}, found {}",
                self.diagnostic_term(a),
                self.diagnostic_term(b)
            )
        })
    }
}
