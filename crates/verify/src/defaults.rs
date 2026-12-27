//! Elaboration for the sealed adapters in Std.Defaults. Like Build.Adapter,
//! these are ordinary constructor applications checked again during replay.
//! Only types are inspected; no value (including a store path) is compared.
use super::*;
use naktam_core::product::{self, GADT_ROW};

// Walk actual payloads, including noncanonical ones made by Record.insert.
// Check both indices: never manufacture a Row with an unrelated key list.
fn schema(ty: &Term) -> Option<BTreeMap<&str, &Term>> {
    fn visit<'a>(
        layout: &'a Term,
        keys: &mut std::slice::Iter<Term>,
        fields: &mut BTreeMap<&'a str, &'a Term>,
    ) -> Option<()> {
        match layout.named() {
            ("#product.End", []) => Some(()),
            ("#product.Fork", [left, right]) => {
                visit(left, keys, fields)?;
                visit(right, keys, fields)
            }
            ("#product.Cell" | "#product.Fact", [key @ Text(k), ty, tail]) => {
                if keys.next()? != key || fields.insert(k, ty).is_some() {
                    return None;
                }
                visit(tail, keys, fields)
            }
            _ => None,
        }
    }
    let (GADT_ROW, [List(keys), layout]) = ty.named() else {
        return None;
    };
    let mut fields = BTreeMap::new();
    let mut keys = keys.iter();
    visit(layout, &mut keys, &mut fields)?;
    keys.next().is_none().then_some(fields)
}

// A fork projection carries the types of both halves. Copying it into every
// field, or putting every let around the entire result, makes replay
// quadratic. Record each label's path through the *result* forks once.
// Noncanonical rows (a cell followed by a fork) can use a shallower scope.
type Branch = Vec<bool>;
fn destinations(row: &Term) -> BTreeMap<&str, Branch> {
    fn visit<'a>(t: &'a Term, path: &mut Branch, out: &mut BTreeMap<&'a str, Branch>) {
        match t.named() {
            (GADT_ROW, [_, layout]) => visit(layout, path, out),
            ("#product.Fork", [l, r]) => {
                for (dir, child) in [(false, l), (true, r)] {
                    path.push(dir);
                    visit(child, path, out);
                    path.pop();
                }
            }
            ("#product.Cell" | "#product.Fact", [Text(k), _, rest]) => {
                out.insert(k, path.clone());
                visit(rest, path, out);
            }
            _ => (),
        }
    }
    let mut out = BTreeMap::new();
    visit(row, &mut vec![], &mut out);
    out
}

// The common path is the lowest branch containing all users of a let.
fn common(a: Option<Branch>, b: Option<Branch>) -> Option<Branch> {
    match (a, b) {
        (Some(mut a), Some(b)) => {
            a.truncate(a.iter().zip(&b).take_while(|(x, y)| x == y).count());
            Some(a)
        }
        (a, b) => a.or(b),
    }
}

// Bindings are emitted children first, so parents always enclose their
// dependents. Stop at an earlier let if the two sources share a scope.
fn share(body: &mut Term, path: &[bool], id: Id, value: Term) {
    if let App(head, args) = body {
        match (&**head, args.as_mut_slice(), path) {
            (Const(n), [_, _, cells], _) if n == "#product.Wrap" => {
                return share(cells, path, id, value);
            }
            (Const(n), [_, _, l, r], [dir, rest @ ..]) if n == "#product.Join" => {
                return share(if *dir { r } else { l }, rest, id, value);
            }
            _ => (),
        }
    }
    let inner = std::mem::replace(body, Local(id, String::new()));
    *body = Lam(id, String::new(), Box::new(inner)).app(value);
}

#[derive(Default)]
struct Projections {
    lets: Vec<(Branch, Id, Term)>,
    fields: BTreeMap<String, Term>,
}
impl Projections {
    fn read(
        &mut self,
        env: &Checker,
        layout: &Term,
        value: Term,
        wanted: &BTreeMap<&str, Branch>,
    ) -> Option<Branch> {
        match layout.named() {
            ("#product.Fork", [l, r]) => {
                let id = env.id();
                let part = |op| call(op, [l.clone(), r.clone(), Local(id, String::new())]);
                let left = self.read(env, l, part("#product.leftPart"), wanted);
                let right = self.read(env, r, part("#product.rightPart"), wanted);
                let path = common(left, right)?;
                self.lets.push((path.clone(), id, value));
                Some(path)
            }
            (name @ ("#product.Cell" | "#product.Fact"), [key @ Text(k), ty, tail]) => {
                let (head, rest) = if name == "#product.Cell" {
                    ("#product.first", "#product.rest")
                } else {
                    ("#product.proof", "#product.more")
                };
                let args = [key.clone(), ty.clone(), tail.clone(), value];
                let path = wanted.get(k.as_str());
                if path.is_some() {
                    self.fields.insert(k.clone(), call(head, args.clone()));
                }
                common(
                    path.cloned(),
                    self.read(env, tail, call(rest, args), wanted),
                )
            }
            _ => None, // End; schema already checked the layout.
        }
    }
    fn from_row(env: &Checker, id: Id, row: &Term, wanted: &BTreeMap<&str, Branch>) -> Self {
        let mut out = Self::default();
        if !wanted.is_empty()
            && let (GADT_ROW, [keys, payload]) = row.named()
        {
            let value = call(
                "#product.unpack",
                [keys.clone(), payload.clone(), Local(id, String::new())],
            );
            out.read(env, payload, value, wanted);
        }
        out
    }
}

// Suggest one close spelling without allocating proportional to an
// arbitrarily long label. Suggestions are never used to select fields.
fn spelling(label: &str, fields: &BTreeMap<&str, &Term>) -> String {
    if label.len() > 64 {
        return String::new();
    }
    let distance = |other: &str| {
        let mut row: Vec<_> = (0..=label.len()).collect();
        for (i, x) in other.bytes().enumerate() {
            let mut prev = std::mem::replace(&mut row[0], i + 1);
            for (j, y) in label.bytes().enumerate() {
                let cost = (prev + usize::from(x != y)).min(1 + row[j].min(row[j + 1]));
                prev = std::mem::replace(&mut row[j + 1], cost);
            }
        }
        row[label.len()]
    };
    fields
        .keys()
        .filter(|k| k.len().abs_diff(label.len()) <= 2)
        .map(|k| (distance(k), k))
        .min()
        .filter(|(n, _)| *n <= 2 && *n < label.len())
        .map_or_else(String::new, |(_, k)| format!("; did you mean `{k}`?"))
}

impl Checker {
    // Give a literal only the types of the fields it supplies. In
    // particular, callbacks and [] get context without requiring the
    // missing fields to be present. Computed rows use the same adapter.
    pub(super) fn partial_schema(
        &mut self,
        e: &Expr,
        base: Option<&Term>,
        target: &Term,
        deep: bool,
    ) -> Result<Option<Term>> {
        let E::Record(false, fields) = &e.kind else {
            return Ok(None);
        };
        let Some(result) = schema(target) else {
            return Ok(None);
        };
        if self.collect_info
            && let Some(span) = &e.span
        {
            let defaults = base.and_then(schema).unwrap_or_default();
            let supplied: BTreeSet<_> = fields.iter().map(|(k, _)| k.as_str()).collect();
            let mut missing = BTreeMap::new();
            for (&k, &ty) in &result {
                if !supplied.contains(k) {
                    let kind = if base.is_none() {
                        "default"
                    } else if defaults.contains_key(k) {
                        "optional"
                    } else {
                        "required"
                    };
                    missing.insert(
                        k.to_owned(),
                        format!("{kind}: {}", self.diagnostic_term(ty)),
                    );
                }
            }
            self.report.configurations.push((span.clone(), missing));
        }
        let mut hint = BTreeMap::new();
        for (label, value) in fields {
            let Some(&want) = result.get(label.as_str()) else {
                let source = if base.is_none() { "default" } else { "input" };
                return Err(self.error(
                    value,
                    format!(
                        "unknown {source} field `{label}` in configuration{}",
                        spelling(label, &result)
                    ),
                ));
            };
            let ty = if deep && schema(want).is_some() {
                // A computed nested patch may also be partial.
                self.partial_schema(value, Some(want), want, true)?
                    .unwrap_or_else(|| self.implicit(&c("Type")))
            } else {
                want.clone()
            };
            hint.insert(label.clone(), ty);
        }
        Ok(Some(self.product_type(hint)))
    }

    pub(super) fn completion_adapter(
        &mut self,
        goal: &Term,
        span: Option<Span>,
    ) -> Result<Option<Term>> {
        let (ctor, base, input, target, deep) = match goal.named() {
            ("Std.Defaults.Complete", [base, input, target]) => {
                ("Std.Defaults.Fill", base, input, target, false)
            }
            ("Std.Defaults.Deep", [base, input]) => ("Std.Defaults.Patch", base, input, base, true),
            _ => return Ok(None),
        };
        if matches!(target, Meta(_)) && !base.metas() && !input.metas() {
            return Err(Diagnostic::new(
                span,
                "record completion needs a result schema; annotate the result or use Defaults.apply with a complete base",
            ));
        }
        // Leave abstract inputs to ordinary lexical dictionary passing.
        let [d, i, r] = [base, input, target].map(|t| self.freshen_layout(self.nf(t)));
        if [&d, &i, &r].iter().any(|t| schema(t).is_none()) {
            return Ok(None);
        }
        let adapter = self.completion_function(&d, &i, &r, deep, "", &span)?;
        Ok(Some(call(
            ctor,
            goal.named().1.iter().cloned().chain([adapter]),
        )))
    }

    fn completion_function(
        &mut self,
        d: &Term,
        i: &Term,
        r: &Term,
        deep: bool,
        path: &str,
        span: &Option<Span>,
    ) -> Result<Term> {
        let error = |msg| Diagnostic::new(span.clone(), msg);
        let (Some(defaults), Some(supplied), Some(result)) = (schema(d), schema(i), schema(r))
        else {
            return Err(error(format!(
                "expected concrete configuration records at `{path}`"
            )));
        };
        let mut nested = BTreeMap::new();
        for (source, fields) in [("default", &defaults), ("input", &supplied)] {
            for (&label, &ty) in fields {
                let Some(&want) = result.get(label) else {
                    return Err(error(format!(
                        "unknown {source} field `{path}{label}` in configuration{}",
                        spelling(label, &result)
                    )));
                };
                if deep && source == "input" && schema(want).is_some() && schema(ty).is_some() {
                    let f = self.completion_function(
                        want,
                        ty,
                        want,
                        true,
                        &format!("{path}{label}."),
                        span,
                    )?;
                    nested.insert(label, f);
                } else if !self.unify(ty, want) || !self.defeq(ty, want) {
                    return Err(error(format!(
                        "invalid {source} field `{path}{label}`: expected {}, found {}",
                        self.diagnostic_term(want),
                        self.diagnostic_term(ty)
                    )));
                }
            }
        }
        let mut paths = destinations(r);
        let mut needed = BTreeMap::new();
        let mut missing = Vec::new();
        for (&label, &ty) in &result {
            if !supplied.contains_key(label) || nested.contains_key(label) {
                if !defaults.contains_key(label) {
                    missing.push(format!("`{path}{label}` : {}", self.diagnostic_term(ty)));
                }
                needed.insert(label, paths[label].clone());
                if !supplied.contains_key(label) {
                    paths.remove(label);
                }
            }
        }
        if !missing.is_empty() {
            let suffix = if missing.len() == 1 { "" } else { "s" };
            return Err(error(format!(
                "missing required field{suffix} {}",
                missing.join(", ")
            )));
        }
        let left = self.id();
        let right = self.id();
        let mut a = Projections::from_row(self, left, d, &needed);
        let b = Projections::from_row(self, right, i, &paths);
        for (label, patch) in b.fields {
            let value = if let Some(f) = nested.remove(label.as_str()) {
                let base = a.fields.remove(&label).unwrap();
                f.annotated(arrow(
                    result[label.as_str()].clone(),
                    arrow(
                        supplied[label.as_str()].clone(),
                        result[label.as_str()].clone(),
                    ),
                ))
                .app(base)
                .app(patch)
            } else {
                patch
            };
            a.fields.insert(label, value);
        }
        let (mut body, _) = product::pack(r.clone(), a.fields)
            .ok_or_else(|| error("invalid configuration layout".into()))?;
        let mut lets = a.lets;
        lets.extend(b.lets);
        lets.sort_by_key(|(path, ..)| std::cmp::Reverse(path.len()));
        for (path, id, value) in lets {
            share(&mut body, &path, id, value);
        }
        Ok(Lam(
            left,
            String::new(),
            Box::new(Lam(right, String::new(), Box::new(body))),
        ))
    }
}
