//! A Ref's result type doesn't determine its reader. Only split a reference
//! into a Store and code when we can recover its actual, closed dictionary.
use super::*;
use closure::Origin;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Wire<'p> {
    function: &'static str,
    args: &'p [T],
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
        if args
            .iter()
            .any(|arg| arg.any(&|t| matches!(t, T::Local(..))))
        {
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
    wire: Wire<'p>,
}

impl<'p> Reader<'p> {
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
        Some(Self { list, wire })
    }

    pub(super) fn layout(&self) -> &'static [u8] {
        if self.list { b"ls" } else { b"s" }
    }

    pub(super) fn sources(&self, c: &mut Compiler<'_, 'p>, value: Expr) -> Result<Expr> {
        let f = if self.list {
            "#worker.sources"
        } else {
            "refStore"
        };
        Ok(call!(Apply, call!(Apply, c.global(f)?, call!(Unit)), value))
    }

    fn restore(&self, c: &mut Compiler<'_, 'p>, value: Expr) -> Result<Expr> {
        let f = if self.list {
            "#worker.restoreList"
        } else {
            "#worker.restore"
        };
        let restore = call!(Apply, c.global(f)?, call!(Unit));
        Ok(call!(
            Apply,
            call!(Apply, restore, self.wire.compile(c)?),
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
