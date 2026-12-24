//! Follow checked forwarding definitions without constructing or evaluating a
//! substituted tree. Every forwarded argument still belongs to its original
//! lexical scope. Binder IDs from separate definitions are never merged.
use super::*;
use closure::Origin;

pub(super) struct Call<'p> {
    pub name: &'p str,
    pub args: Vec<&'p T>,
    pub via: Vec<String>,
}

fn unannotated(mut t: &T) -> &T {
    while let T::Ann(value, _) = t {
        t = value;
    }
    t
}

// Wrapper arguments may be direct parameters or closed expressions. A local
// helper may also forward a binding from its lexical scope. Substitution is
// deliberately one step: an actual argument's IDs belong to the caller.
fn argument<'p>(
    t: &'p T,
    bindings: &BTreeMap<Id, &'p T>,
    scope: Option<&Scope<'p>>,
) -> Option<&'p T> {
    let t = unannotated(t);
    if let T::Local(id, _) = t {
        if let Some(arg) = bindings.get(id) {
            return Some(arg);
        }
        if let Some(scope) = scope
            && scope.get(id).is_some()
        {
            return Some(reference::resolve(t, scope));
        }
    }
    fn lexical_locals(t: &T, scope: &Scope<'_>, bindings: &BTreeMap<Id, &T>, out: &mut Vec<Id>) {
        if let T::Local(id, _) = t
            && !bindings.contains_key(id)
            && scope.get(id).is_some()
        {
            out.push(*id);
        }
        t.children(|child| lexical_locals(child, scope, bindings, out));
    }
    let mut lexical = vec![];
    if let Some(scope) = scope {
        lexical_locals(t, scope, bindings, &mut lexical);
    }
    reference::closed(t, &mut lexical).then_some(t)
}

pub(super) fn resolve<'p>(
    program: &'p Verified,
    mut head: &'p T,
    args: &'p [T],
    mut scope: Option<&Scope<'p>>,
) -> Option<Call<'p>> {
    let mut args: Vec<_> = args.iter().collect();
    let mut seen = BTreeSet::new();
    let mut via = vec![];
    // Each checked definition is visited at most once. This bounds traversal
    // by the program itself, including cyclic aliases, without executing it.
    loop {
        head = unannotated(head);
        if let T::Const(name) = head
            && matches!(
                name.as_str(),
                "Std.Persist.persist" | "Std.Interface.persist"
            )
        {
            return (!via.is_empty()).then_some(Call { name, args, via });
        }
        let (mut body, lexical) = match head {
            T::Const(name) => {
                via.push(name.clone());
                (program.definitions().get(name)?, None)
            }
            T::Local(id, name) => {
                let scope = scope?;
                let Origin::Let(_, value) = scope.get(id)? else {
                    return None;
                };
                via.push(name.clone());
                (*value, Some(scope))
            }
            _ => return None,
        };
        if !seen.insert(std::ptr::from_ref(body)) {
            return None;
        }
        let mut bindings = BTreeMap::new();
        let mut supplied = args.into_iter();
        loop {
            body = unannotated(body);
            let T::Lam(b, _, next) = body else { break };
            bindings.insert(b.id, supplied.next()?);
            body = next;
        }
        let (next, forwarded) = body.split();
        // Calls to a runtime callback, matches and monadic sequencing are
        // outside the forwarding subset, even if they eventually persist.
        if !matches!(next, T::Const(_) | T::Local(..))
            || matches!(next, T::Local(id, _) if bindings.contains_key(id))
        {
            return None;
        }
        args = forwarded
            .iter()
            .map(|arg| argument(arg, &bindings, lexical))
            .collect::<Option<Vec<_>>>()?;
        args.extend(supplied);
        head = next;
        scope = lexical;
    }
}
