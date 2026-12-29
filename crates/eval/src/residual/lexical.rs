//! Capture a known artifact at its use without forcing a row or map.
use super::*;

// Only the checked eliminator chain for a direct projection. Wide products
// can descend both sides of a fork before reaching the selected cell.
pub(super) fn field(t: &T) -> Option<(Id, &str)> {
    let (root, key) = field_root(t)?;
    let ("#product.unpack", [_, _, T::Local(id, _)]) = root.named() else {
        return None;
    };
    Some((*id, key))
}

fn field_root(t: &T) -> Option<(&T, &str)> {
    let ("#product.first", [T::Text(key), _, _, payload]) = t.named() else {
        return None;
    };
    let mut cell = payload;
    loop {
        cell = match cell.named() {
            ("#product.rest", [_, _, _, tail])
            | ("#product.leftPart" | "#product.rightPart", [_, _, tail]) => tail,
            _ => return Some((cell, key)),
        };
    }
}

// The input row (or a record literal) may itself still be suspended. Only
// look through a complete constructor spine with literal labels: evaluating
// a computed tail or label could otherwise be observable. Fields stay lazy.
fn literal_field<'p>(row: &'p T, key: &str) -> Option<&'p T> {
    let ("#product.Wrap", [_, _, payload]) = row.named() else {
        return None;
    };
    let mut pending = vec![payload];
    let mut found = None;
    while let Some(cell) = pending.pop() {
        match cell.named() {
            ("#product.Nil", []) => (),
            ("#product.Join", [_, _, left, right]) => pending.extend([left, right]),
            ("#product.Cons", [T::Text(label), _, _, value, tail]) => {
                if label == key && found.replace(value).is_some() {
                    return None;
                }
                pending.push(tail);
            }
            _ => return None,
        }
    }
    found
}

struct LiteralProbe<'a> {
    map: Id,
    key: &'a str,
}

// Map reads elaborate to an annotated lambda specialized to the manifest.
// Follow its actual probe operands, not the surface spelling or binder names.
// Only a hit returning its argument unchanged is itself a projection. For
// other probes, restrict the map only if this is its sole observation.
fn literal_probe(t: &T) -> Option<LiteralProbe<'_>> {
    fn binder(t: &T) -> Option<(Id, &T)> {
        let T::Lam(b, _, body) = t else { return None };
        Some((b.id, body))
    }
    let (T::Ann(adapter, _), [ty, T::Local(id, _), T::Text(key), rest @ ..]) = t.split() else {
        return None;
    };
    if !ty.is_producer() {
        return None;
    }
    let (a, body) = binder(adapter)?;
    let (m, body) = binder(body)?;
    let (k, body) = binder(body)?;
    let probe = match rest {
        [] => body,
        [_] => binder(body)?.1,
        _ => return None,
    };
    let ("#map.probe", [element, _, map, label, result, hit, miss]) = probe.named() else {
        return None;
    };
    let local = |x: &T, id| matches!(x, T::Local(i, _) if *i == id);
    if !local(element, a) || !local(map, m) || !local(label, k) {
        return None;
    }
    if rest.is_empty() {
        if [result, hit, miss].iter().any(|x| x.any(&|v| local(v, m))) {
            return None;
        }
    } else {
        let (value, body) = binder(hit)?;
        if !local(result, a) || !local(body, value) || !matches!(miss, T::Lam(..)) {
            return None;
        }
    }
    Some(LiteralProbe { map: *id, key })
}

// In particular, never look through a pending replacement to its base map.
fn known_map<'p>(env: &Locals<'p>, id: Id) -> Option<Arc<Env<'p>>> {
    match env.get(&id)?.as_ref() {
        KnownMap(fields) => Some(fields.clone()),
        Deferred(cell) => match &*cell.try_read().ok()? {
            Suspension::Ready(KnownMap(fields)) => Some(fields.clone()),
            _ => None,
        },
        _ => None,
    }
}

pub(super) enum Selection {
    Raw,
    Reference,
}

#[derive(Clone)]
pub(super) enum Leaf<'p> {
    Projected(Arc<Value<'p>>),
    Artifact(Export),
    SelectedRef(Export),
    ProbeMap(Option<(String, Export)>),
}
pub(super) type Leaves<'p> = BTreeMap<*const T, Leaf<'p>>;

#[derive(Default)]
struct Uses<'p> {
    locals: BTreeSet<Id>,
    leaves: Leaves<'p>,
}

// Only specialize the checked forwarding body. The reader itself is
// reapplied unchanged, never inferred from the payload type.
pub(super) fn selected_ref_adapter(program: &Verified) -> bool {
    let Some(T::Lam(d, _, body)) = program.definitions().get("Std.Object.select") else {
        return false;
    };
    let T::Lam(k, _, body) = body.as_ref() else {
        return false;
    };
    let ("Std.Object.artifactRef", [selection]) = body.named() else {
        return false;
    };
    matches!(selection.named(), ("output", [T::Local(i,_), T::Local(j,_)]) if *i == d.id && *j == k.id)
}

// Keep the original delayed field (including its reader) rather than
// serializing unrelated siblings when the projection is not a raw handle.
fn projected<'p>(env: &Locals<'p>, t: &'p T) -> Option<Arc<Value<'p>>> {
    let (root, key) = field_root(t)?;
    project_cells(env, root, key)
}

// Wide inputs share unpack and fork projections through ordinary lets.
// Follow only those checked steps, in each suspension's own environment.
// A forced prefix is a payload, not a wrapped row. Both representations
// must still have a unique literal field; never force a pending sibling.
fn project_cells<'p>(env: &Locals<'p>, root: &'p T, key: &str) -> Option<Arc<Value<'p>>> {
    let (id, wrapped) = match root.named() {
        ("#product.unpack", [_, _, T::Local(id, _)]) => (id, true),
        ("#product.leftPart" | "#product.rightPart", [_, _, T::Local(id, _)]) => (id, false),
        _ if let T::Local(id, _) = root => (id, false),
        _ => return None,
    };
    let fields = |v: &Value<'p>| {
        if wrapped {
            v.row_fields()
        } else {
            v.payload_fields()
        }
    };
    let mut fields = match env.get(id)?.as_ref() {
        Deferred(cell) => match &*cell.try_read().ok()? {
            Suspension::Ready(row) => fields(row)?,
            Suspension::Pending(e, step, _) if !wrapped => return project_cells(e, step, key),
            Suspension::Pending(e, row, _) => {
                return Some(Arc::new(Machine::delay(e, literal_field(row, key)?).ok()?));
            }
        },
        row => fields(row)?,
    };
    fields.remove(key)
}

impl<'p> Uses<'p> {
    fn visit(&mut self, c: &mut Compiler<'_, 'p>, env: &Locals<'p>, t: &'p T) {
        if self.leaves.contains_key(&std::ptr::from_ref(t)) {
            return;
        }
        if matches!(t, T::Local(..) | T::App(..))
            && let Some(leaf) = c.lexical_artifact(env, t)
        {
            self.leaves.insert(t, leaf);
            return;
        }
        if let Some(value) = projected(env, t) {
            self.leaves.insert(t, Leaf::Projected(value));
            return;
        }
        // Leave both checked branches intact. Only this argument site gets
        // a smaller map; other uses of the same local see all keys.
        if let T::App(_, args) = t
            && args.len() == 3
            && let Some(probe) = literal_probe(t)
            && let Some(binding) = c.probe_map(env, &probe)
        {
            self.leaves.insert(&args[1], binding);
        }
        match t {
            T::Local(id, _) => {
                self.locals.insert(*id);
            }
            _ => runtime_children(c.machine, t, |x| self.visit(c, env, x)),
        }
    }
}

impl<'p> Compiler<'_, 'p> {
    fn probe_map(&mut self, env: &Locals<'p>, probe: &LiteralProbe<'_>) -> Option<Leaf<'p>> {
        let fields = known_map(env, probe.map)?;
        let entry = match fields.get(probe.key) {
            Some(value) => {
                let Leaf::Artifact(r) = self.known_artifact(value)? else {
                    return None;
                };
                Some((probe.key.to_owned(), r))
            }
            None => None,
        };
        Some(Leaf::ProbeMap(entry))
    }

    fn reused_selection(
        &mut self,
        env: &Locals<'p>,
        producer: &'p T,
        name: &str,
    ) -> Option<Export> {
        let Leaf::Artifact(Export::Drv(drv)) = self.lexical_artifact(env, producer)? else {
            return None;
        };
        let selected = Export::Selected {
            drv,
            name: name.to_owned(),
        };
        if self.captures.contains(&selected) || self.later_selections.contains(&selected) {
            return Some(selected);
        }
        self.missed_selections.push(selected);
        None
    }
    fn lexical_artifact(&mut self, env: &Locals<'p>, t: &'p T) -> Option<Leaf<'p>> {
        // Selecting a known producer is not enough to demand its output:
        // this site may be in an untaken branch. Reuse only an independently
        // captured Store with the same symbolic producer and output name.
        if let Some((producer, name, kind)) = self.output_selection(t) {
            let selected = self.reused_selection(env, producer, name)?;
            return Some(match kind {
                Selection::Raw => Leaf::Artifact(selected),
                Selection::Reference => Leaf::SelectedRef(selected),
            });
        }
        let value = match t {
            T::Local(id, _) => env.get(id)?.clone(),
            T::App(_, args)
                if args.len() == 4
                    && let Some(probe) = literal_probe(t) =>
            {
                known_map(env, probe.map)?.get(probe.key)?.clone()
            }
            T::App(..) => {
                return self.known_artifact(projected(env, t)?.as_ref());
            }
            T::Const(name) => {
                let Object(r) = self.machine.globals.get(name)?.as_ref() else {
                    return None;
                };
                return Some(Leaf::Artifact(r.clone()));
            }
            T::Ann(x, _) => return self.lexical_artifact(env, x),
            _ => return None,
        };
        self.known_artifact(&value)
    }
    fn known_artifact(&mut self, value: &Value<'p>) -> Option<Leaf<'p>> {
        // Mixed manifest fields start as symbolic input slots. A local alias
        // may still be a suspended projection or have been forced already.
        match value {
            Object(r) => Some(Leaf::Artifact(r.clone())),
            Deferred(cell) => match &*cell.try_read().ok()? {
                Suspension::Ready(v) => self.known_artifact(v),
                Suspension::Pending(e, term, _) => self.lexical_artifact(e, term),
            },
            // Forcing a local before the read memoizes its constructor, not
            // the call to select. Only restore the original closed reader
            // from artifactRef itself, never a user view with the same type.
            Ctor(tag, 0, args) if tag == "ProvidedRef" => {
                let program = self.machine.verified?;
                let T::Lam(s, _, body) = program.definitions().get("Std.Object.artifactRef")?
                else {
                    return None;
                };
                let ("ProvidedRef", [_, T::Local(i, _), T::Lam(x, _, reader)]) = body.named()
                else {
                    return None;
                };
                let Closure(_, _, actual) = args.last()? else {
                    return None;
                };
                if *i != s.id
                    || !matches!(reader.as_ref(), T::Local(id, _) if *id == x.id)
                    || !std::ptr::eq(*actual, reader.as_ref())
                {
                    return None;
                }
                Some(Leaf::SelectedRef(value.reference_object()?))
            }
            _ => None,
        }
    }

    pub(super) fn close(&mut self, env: &Locals<'p>, term: &'p T) -> Result<(Expr, Expr)> {
        let mut uses = Uses::default();
        uses.visit(self, env, term);
        let mut captured = call!(Environment);
        for id in uses.locals {
            let Some(v) = env.get(&id) else { continue };
            captured = call!(Extend, captured, Word(id.into()), self.value(v)?);
        }
        // The same body can close over different rows. Never reuse a term's
        // substitution outside this particular closure or across worker ABIs.
        Ok((captured, self.root_function(term, uses.leaves)?))
    }
}
