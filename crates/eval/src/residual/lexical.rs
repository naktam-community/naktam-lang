//! Capture a known artifact at its use without forcing a row or map.
use super::*;

// Only the checked eliminator chain for a direct projection. Wide products
// can descend both sides of a fork before reaching the selected cell.
pub(super) fn field(t: &T) -> Option<(Id, &str)> {
    let ("#product.first", [T::Text(key), _, _, payload]) = t.named() else {
        return None;
    };
    let mut cell = payload;
    loop {
        cell = match cell.named() {
            ("#product.unpack", [_, _, T::Local(id, _)]) => return Some((*id, key)),
            ("#product.rest", [_, _, _, tail])
            | ("#product.leftPart" | "#product.rightPart", [_, _, tail]) => tail,
            _ => return None,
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
    manifest: &'a T,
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
    let (T::Ann(adapter, _), [T::Const(ty), T::Local(id, _), T::Text(key), rest @ ..]) = t.split()
    else {
        return None;
    };
    if ty != "Drv" {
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
    let ("#map.probe", [element, manifest, map, label, result, hit, miss]) = probe.named() else {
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
    Some(LiteralProbe {
        map: *id,
        key,
        manifest,
    })
}

// In particular, never look through a pending replacement to its base map.
fn known_map<'p>(env: &Locals<'p>, id: Id) -> Option<Rc<Env<'p>>> {
    match env.get(&id)?.as_ref() {
        KnownMap(fields) => Some(fields.clone()),
        Deferred(cell) => match &*cell.try_borrow().ok()? {
            Suspension::Ready(KnownMap(fields)) => Some(fields.clone()),
            _ => None,
        },
        _ => None,
    }
}

#[derive(Clone)]
pub(super) enum Leaf {
    Artifact(Export),
    ProbeMap(Option<(String, Export)>),
    Erased,
}
pub(super) type Leaves = BTreeMap<*const T, Leaf>;

#[derive(Default)]
struct Uses {
    locals: BTreeSet<Id>,
    leaves: Leaves,
}

impl Uses {
    fn visit<'p>(&mut self, c: &mut Compiler<'_, 'p>, env: &Locals<'p>, t: &'p T) {
        if self.leaves.contains_key(&std::ptr::from_ref(t)) {
            return;
        }
        if matches!(t, T::Local(..) | T::App(..))
            && let Some(leaf) = c.lexical_artifact(env, t)
        {
            self.leaves.insert(t, Leaf::Artifact(leaf));
            return;
        }
        // Leave both checked branches intact. Only this argument site gets
        // a smaller map; other uses of the same local see all keys. The
        // probe's erased index must not embed the other keys in native code.
        if let T::App(_, args) = t
            && args.len() == 3
            && let Some(probe) = literal_probe(t)
            && let Some(binding) = c.probe_map(env, &probe)
        {
            self.leaves.insert(&args[1], binding);
            self.leaves.insert(probe.manifest, Leaf::Erased);
        }
        match t {
            T::Local(id, _) => {
                self.locals.insert(*id);
            }
            T::Lam(_, _, body) | T::Ann(body, _) => self.visit(c, env, body),
            T::Pi(..) => (),
            _ => t.children(|x| self.visit(c, env, x)),
        }
    }
}

impl<'p> Compiler<'_, 'p> {
    fn probe_map(&mut self, env: &Locals<'p>, probe: &LiteralProbe<'_>) -> Option<Leaf> {
        let fields = known_map(env, probe.map)?;
        let entry = match fields.get(probe.key) {
            Some(value) => Some((probe.key.to_owned(), self.known_artifact(value)?)),
            None => None,
        };
        Some(Leaf::ProbeMap(entry))
    }

    fn lexical_artifact(&mut self, env: &Locals<'p>, t: &'p T) -> Option<Export> {
        // Selecting a known producer is not enough to demand its output:
        // this site may be in an untaken branch. Reuse only an independently
        // captured Store with the same symbolic producer and output name.
        if let Some((producer, name)) = self.output_selection(t) {
            let Export::Drv(drv) = self.lexical_artifact(env, producer)? else {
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
            return None;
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
                let (id, key) = field(t)?;
                let row = env.get(&id)?;
                let mut fields = match row.as_ref() {
                    Deferred(cell) => match &*cell.try_borrow().ok()? {
                        Suspension::Ready(row) => row.row_fields()?,
                        Suspension::Pending(e, row) => {
                            return self.lexical_artifact(e, literal_field(row, key)?);
                        }
                    },
                    row => row.row_fields()?,
                };
                fields.remove(key)?
            }
            T::Const(name) => {
                let Object(r) = self.machine.globals.get(name)?.as_ref() else {
                    return None;
                };
                return Some(r.clone());
            }
            T::Ann(x, _) => return self.lexical_artifact(env, x),
            _ => return None,
        };
        self.known_artifact(&value)
    }
    fn known_artifact(&mut self, value: &Value<'p>) -> Option<Export> {
        // Mixed manifest fields start as symbolic input slots. A local alias
        // may still be a suspended projection or have been forced already.
        match value {
            Object(r) => Some(r.clone()),
            Deferred(cell) => match &*cell.try_borrow().ok()? {
                Suspension::Ready(Object(r)) => Some(r.clone()),
                Suspension::Pending(e, term) => self.lexical_artifact(e, term),
                _ => None,
            },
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
