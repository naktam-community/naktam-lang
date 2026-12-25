//! Recover a single closed reader for a data reference across checked calls.
//! Follow value origins backwards, not execution: a choice requires evidence
//! from both arms, and a shared function requires evidence from every caller.
use super::*;
use std::cell::OnceCell;

pub(super) struct Readers<'p> {
    program: &'p Verified,
    index: OnceCell<Index<'p>>,
}

impl<'p> Readers<'p> {
    pub(super) fn new(program: &'p Verified) -> Self {
        Self {
            program,
            index: OnceCell::new(),
        }
    }

    pub(super) fn is_selection(&self, t: &T) -> bool {
        matches!(t.named(), ("Std.Object.select", [_, _]))
            && lexical::selected_ref_adapter(self.program)
    }

    pub(super) fn infer(&self, t: &'p T, list: bool, field: Option<&str>) -> Option<Wire<'p>> {
        let index = self.index.get_or_init(|| Index::new(self.program));
        let mut proof = Proof {
            index,
            wire: None,
            remaining: 4096,
        };
        proof.visit(
            t,
            Demand {
                list,
                field,
                applied: 0,
            },
            0,
        )?;
        proof.wire
    }
}

// Binder ids are local to a definition. Index uses by their exact position
// in the immutable checked tree. No address is emitted into worker code.
#[derive(Clone, Copy)]
enum Source<'p> {
    Value(&'p T),
    Parameter(&'p T, usize),
}

struct Index<'p> {
    program: &'p Verified,
    locals: BTreeMap<*const T, Source<'p>>,
    calls: BTreeMap<*const T, Vec<&'p [T]>>,
    pending: Vec<&'p T>,
}

impl<'p> Index<'p> {
    fn new(program: &'p Verified) -> Self {
        let mut index = Self {
            program,
            locals: BTreeMap::new(),
            calls: BTreeMap::new(),
            pending: vec![],
        };
        if let Some(entry) = program.entry() {
            index.scan(entry, &mut BTreeMap::new(), None);
        } else if let Some(main) = program.definitions().get("main") {
            index.pending.push(main);
        }
        while let Some(body) = index.pending.pop() {
            index.scan(body, &mut BTreeMap::new(), Some((body, 0)));
        }
        index
    }

    fn scan(
        &mut self,
        t: &'p T,
        env: &mut BTreeMap<Id, Source<'p>>,
        owner: Option<(&'p T, usize)>,
    ) {
        match t {
            T::Ann(value, _) => return self.scan(value, env, owner),
            T::Pi(..) => return,
            T::Lam(b, _, body) => {
                if let Some((function, i)) = owner {
                    env.insert(b.id, Source::Parameter(function, i));
                    self.scan(body, env, Some((function, i + 1)));
                    env.remove(&b.id);
                } else {
                    self.scan(body, env, None);
                }
                return;
            }
            _ => (),
        }
        let (head, args) = t.split();
        if let (T::Lam(b, _, body), [rhs]) = (head, args) {
            self.scan(rhs, env, Some((rhs, 0)));
            env.insert(b.id, Source::Value(rhs));
            self.scan(body, env, None);
            env.remove(&b.id);
            return;
        }
        if let Some((action, b, body)) = reference::build_bind(t) {
            self.scan(action, env, None);
            env.insert(b.id, Source::Value(action));
            self.scan(body, env, None);
            env.remove(&b.id);
            return;
        }
        match head {
            T::Const(name) => {
                if let Some(body) = self.program.definitions().get(name) {
                    let calls = self.calls.entry(body).or_default();
                    if calls.is_empty() {
                        self.pending.push(body);
                    }
                    calls.push(args);
                }
            }
            T::Local(id, _) => {
                if let Some(&source) = env.get(id) {
                    self.locals.insert(head, source);
                    if let Source::Value(rhs) = source {
                        self.calls.entry(rhs).or_default().push(args);
                    }
                }
            }
            _ => return t.children(|child| self.scan(child, env, None)),
        }
        // A bare function value is recorded with zero arguments. It may
        // escape to an unknown caller, so its parameters cannot be assumed.
        for arg in args {
            self.scan(arg, env, None);
        }
    }
}

#[derive(Clone, Copy)]
struct Demand<'a> {
    list: bool,
    field: Option<&'a str>,
    applied: usize,
}

struct Proof<'a, 'p> {
    index: &'a Index<'p>,
    wire: Option<Wire<'p>>,
    remaining: usize,
}

impl<'p> Proof<'_, 'p> {
    fn visit(&mut self, t: &'p T, mut want: Demand<'_>, depth: usize) -> Option<()> {
        // Recursive or excessively branching proofs simply keep the checked path.
        if depth >= 96 {
            return None;
        }
        let next = depth + 1;
        self.remaining = self.remaining.checked_sub(1)?;
        match t {
            T::Ann(value, _) => return self.visit(value, want, next),
            T::Lam(_, _, body) => {
                want.applied = want.applied.checked_sub(1)?;
                return self.visit(body, want, next);
            }
            _ => (),
        }
        let (head, args) = t.split();
        if let (T::Lam(_, _, body), [_]) = (head, args) {
            return self.visit(body, want, next);
        }
        if let Some((_, _, body)) = reference::build_bind(t) {
            return self.visit(body, want, next);
        }
        let direct = !want.list && want.field.is_none() && want.applied == 0;
        let wire = match t.named() {
            ("Std.Persist.persist", [_, _, dictionary, _]) if direct => {
                Wire::dictionary(dictionary)?
            }
            ("Std.Build.persist" | "Std.Build.reference", xs @ [_, _, _]) if direct => {
                Wire::closed("Std.Persist.codecWire", &xs[..2])?
            }
            ("pure" | "Std.Build.pure", [_, value]) => return self.visit(value, want, next),
            ("monadPure", [T::Const(m), T::Const(d), _, value])
                if m == "Build" && d == "buildMonad" =>
            {
                return self.visit(value, want, next);
            }
            ("Std.Build.traverse", [_, _, save, _]) if want.list && want.applied == 0 => {
                want.list = false;
                want.applied = 1;
                return self.visit(save, want, next);
            }
            ("recBool" | "foldBool", [_, yes, no, test @ ..]) if test.len() <= 1 => {
                // A matching lambda is ascribed before its scrutinee is
                // applied. In that case the last argument is on the spine.
                if test.is_empty() {
                    want.applied = want.applied.checked_sub(1)?;
                }
                self.visit(yes, want, next)?;
                return self.visit(no, want, next);
            }
            // A failed Build cannot supply a reference. A proof still needs
            // at least one actual reader; all-failure paths don't qualify.
            ("failBuild", [_, _]) => return Some(()),
            ("#product.first", [T::Text(key), _, _, payload]) if direct => {
                let mut cell = payload;
                while let ("#product.rest", [_, _, _, tail]) = cell.named() {
                    cell = tail;
                }
                let ("#product.unpack", [_, _, row]) = cell.named() else {
                    return None;
                };
                return self.visit(
                    row,
                    Demand {
                        field: Some(key),
                        ..want
                    },
                    next,
                );
            }
            ("#product.Wrap", [_, _, payload]) if !want.list && want.applied == 0 => {
                let key = want.field.take()?;
                let mut cell = payload;
                while let ("#product.Cons", [T::Text(label), _, _, value, tail]) = cell.named() {
                    if label == key {
                        return self.visit(value, want, next);
                    }
                    cell = tail;
                }
                return None;
            }
            _ => {
                want.applied += args.len();
                return match head {
                    T::Ann(..) | T::App(..) => self.visit(head, want, next),
                    T::Const(name) => {
                        self.visit(self.index.program.definitions().get(name)?, want, next)
                    }
                    T::Local(..) => match *self.index.locals.get(&std::ptr::from_ref(head))? {
                        Source::Value(value) => self.visit(value, want, next),
                        Source::Parameter(function, i) => {
                            for args in self.index.calls.get(&std::ptr::from_ref(function))? {
                                self.visit(args.get(i)?, want, next)?;
                            }
                            Some(())
                        }
                    },
                    _ => None,
                };
            }
        };
        // Equality is structural on the closed, replayed dictionary arguments,
        // not on the payload type, a printed name, or a runtime closure.
        if self.wire.is_some_and(|previous| previous != wire) {
            return None;
        }
        self.wire = Some(wire);
        Some(())
    }
}
