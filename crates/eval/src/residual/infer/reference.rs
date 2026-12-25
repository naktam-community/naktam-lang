//! A Ref's result type doesn't determine its reader. Only split a reference
//! into a Store and code when we can recover its actual, closed dictionary.
use super::*;
use closure::Origin;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Wire<'p> {
    function: &'static str,
    args: [&'p T; 2],
}

// Normalized codec arguments can contain their own lambdas. Only free locals
// require a generator environment that cannot cross this boundary.
pub(super) fn closed(t: &T, bound: &mut Vec<Id>) -> bool {
    match t {
        T::Local(id, _) => bound.contains(id),
        T::Lam(b, _, body) => {
            bound.push(b.id);
            let result = closed(body, bound);
            bound.pop();
            result
        }
        T::Pi(_, id, _, domain, range) => {
            if !closed(domain, bound) {
                return false;
            }
            bound.push(*id);
            let result = closed(range, bound);
            bound.pop();
            result
        }
        _ => {
            let mut result = true;
            t.children(|child| result &= closed(child, bound));
            result
        }
    }
}

impl<'p> Wire<'p> {
    pub(super) fn dictionary(d: &'p T) -> Option<Self> {
        match d.named() {
            ("Std.Persist.plain", args @ [_, _]) => Self::closed("Std.Persist.wire", args),
            ("Std.Persist.using", args @ [_, _]) => Self::closed("Std.Persist.codecWire", args),
            _ => None,
        }
    }

    pub(super) fn closed(function: &'static str, args: &'p [T]) -> Option<Self> {
        let [a, b] = args else { return None };
        Self::from_terms(function, [a, b])
    }

    pub(super) fn from_terms(function: &'static str, args: [&'p T; 2]) -> Option<Self> {
        if !args.iter().all(|arg| closed(arg, &mut vec![])) {
            return None;
        }
        Some(Self { function, args })
    }

    pub(super) fn compile(&self, c: &mut Compiler<'_, 'p>) -> Result<Expr> {
        let mut wire = c.global(self.function)?;
        for arg in self.args {
            wire = call!(Apply, wire, call!(Delay, current(), c.function(arg)?));
        }
        Ok(wire)
    }
}

pub(super) fn build_bind(t: &T) -> Option<(&T, Binder, &T)> {
    match t.named() {
        ("monadBind", [T::Const(m), T::Const(d), _, _, action, T::Lam(b, _, body)])
            if m == "Build" && d == "buildMonad" =>
        {
            Some((action, *b, body))
        }
        ("bind" | "Std.Build.bind", [_, _, action, T::Lam(b, _, body)]) => Some((action, *b, body)),
        _ => None,
    }
}

pub(super) fn resolve<'p>(mut t: &'p T, scope: &Scope<'p>) -> &'p T {
    loop {
        match t {
            T::Ann(value, _) => t = value,
            T::Local(id, _) if let Some(Origin::Let(_, value)) = scope.get(id) => t = value,
            _ => return t,
        }
    }
}

pub(super) struct Reader<'p> {
    list: bool,
    wire: Option<Wire<'p>>,
    saved: bool,
    artifact: bool,
}

impl<'p> Reader<'p> {
    // Saved's private constructor fixes its actual reader in the checked type.
    pub(super) fn saved(ty: &'p T, list: bool) -> Option<Self> {
        let ("Std.Interface.Saved", args @ [_, _]) = ty.named() else {
            return None;
        };
        Some(Self {
            list,
            wire: Some(Wire::closed("Std.Interface.wire", args)?),
            saved: true,
            artifact: false,
        })
    }

    pub(super) fn artifact() -> Self {
        Self {
            list: false,
            wire: None,
            saved: false,
            artifact: true,
        }
    }

    pub(super) fn infer(t: &'p T, list: bool, scope: &Scope<'p>) -> Option<Self> {
        Self::from_source(t, list, None, scope)
    }

    pub(super) fn from_source(
        t: &'p T,
        list: bool,
        field: Option<&str>,
        scope: &Scope<'p>,
    ) -> Option<Self> {
        let wire = scope.readers.infer(t, list, field)?;
        Some(Self {
            list,
            wire: Some(wire),
            saved: false,
            artifact: false,
        })
    }

    pub(super) fn layout(&self) -> &'static [u8] {
        if self.list { b"ls" } else { b"s" }
    }

    pub(super) fn sources(&self, c: &mut Compiler<'_, 'p>, value: Expr) -> Result<Expr> {
        let f = match (self.saved, self.list) {
            (true, true) => "Std.Interface.savedStores",
            (true, false) => "Std.Interface.savedStore",
            (false, true) => "#worker.sources",
            (false, false) => "refStore",
        };
        let mut source = call!(Apply, c.global(f)?, call!(Unit));
        if self.saved {
            source = call!(Apply, source, call!(Unit));
        }
        Ok(call!(Apply, source, value))
    }

    fn restore(&self, c: &mut Compiler<'_, 'p>, value: Expr) -> Result<Expr> {
        if self.saved {
            let f = if self.list {
                "Std.Interface.restoreSavedList"
            } else {
                "Std.Interface.restoreSaved"
            };
            let mut restore = c.global(f)?;
            for arg in self.wire.expect("saved readers have a wire").args {
                restore = call!(Apply, restore, call!(Delay, current(), c.function(arg)?));
            }
            return Ok(call!(Apply, restore, value));
        }
        if self.artifact {
            return Ok(call!(Apply, c.global("Std.Object.artifactRef")?, value));
        }
        let f = if self.list {
            "#worker.restoreList"
        } else {
            "#worker.restore"
        };
        let restore = call!(Apply, c.global(f)?, call!(Unit));
        Ok(call!(
            Apply,
            call!(
                Apply,
                restore,
                self.wire
                    .expect("inferred readers have a wire")
                    .compile(c)?
            ),
            value
        ))
    }
}

impl<'p> Plan<'p> {
    // Rebind each slot once, before either lexical helpers or applied
    // arguments look it up. Only ordered Stores cross the existing ABI.
    pub(super) fn restore(&self, child: &mut Compiler<'_, 'p>, job: Expr) -> Result<Expr> {
        let mut env = current();
        for (i, capture) in self.captures.iter().enumerate() {
            if let Some(reader) = &capture.reader {
                let stores = call!(Lookup, Expr::Env, Word(i as u64));
                env = call!(Extend, env, Word(i as u64), reader.restore(child, stores)?);
            }
        }
        if self.captures.iter().all(|capture| capture.reader.is_none()) {
            return Ok(job);
        }
        let id = child.functions.len();
        child.functions.push(job);
        Ok(call!(Delay, env, Word(id as u64)))
    }
}
