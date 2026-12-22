//! Lexical computational arguments. A slot is a frontend meta, never a proof
//! certificate. Search only constructs applications of already checked names.
use super::*;

pub(super) fn unary(t: &Term) -> bool {
    matches!(t, Pi(Mode::Explicit,_,_,a,b) if **a == c("Type") && **b == c("Type"))
}

// A specialized family has a trailing telescope (a : Type) -> ... -> D m a.
// Keep D m as its nominal search key, without unfolding structural aliases.
pub(super) fn key(mut ty: &Term) -> Option<Term> {
    let mut params = vec![];
    while let Pi(Mode::Explicit, i, _, a, b) = ty {
        if **a != c("Type") {
            return None;
        }
        params.push(*i);
        ty = b;
    }
    let (name, args) = ty.named();
    if name.is_empty() || name == "Record" {
        return None;
    }
    let (fixed, trailing) = args.split_at(args.len().checked_sub(params.len())?);
    if !trailing
        .iter()
        .zip(params)
        .all(|(v, i)| matches!(v,Local(j,_) if i==*j))
    {
        return None;
    }
    Some(call(name, fixed.iter().cloned()))
}

pub(super) fn record_family(defs: &BTreeMap<String, Term>, name: &str) -> bool {
    // Follow aliases only for classification; the search key always keeps
    // the declared head, not the structurally identical underlying record.
    let mut next = name;
    for _ in 0..96 {
        let Some(mut body) = defs.get(next) else {
            return false;
        };
        while let Lam(_, _, inner) = body {
            body = inner;
        }
        next = body.named().0;
        if next == "Record" {
            return true;
        }
    }
    false
}
fn namespace(name: &str) -> &str {
    match name.rsplit_once('.') {
        Some(("#local" | "#exports", _)) | None => "",
        Some((ns, _)) => ns,
    }
}
#[derive(Default)]
pub(super) struct Scope {
    // Dictionary Pis replay as ordinary inferred Pis. IDs are stable across
    // the checked prelude snapshot and fresh for each subsequent declaration.
    pub binders: BTreeMap<Id, Option<Span>>,
    locals: BTreeMap<Id, usize>,
    pub depth: usize,
    pending: BTreeMap<Id, Request>,
    candidates: BTreeMap<String, Vec<Binding>>,
    module: String,
    imports: BTreeSet<String>,
    main: bool,
}
struct Request {
    goal: Term,
    span: Option<Span>,
    origin: Origin,
    locals: Vec<Binding>,
}
#[derive(Clone, Copy, Default, PartialEq)]
pub(super) enum Origin {
    #[default]
    Generic,
    Arrow,
    Legacy,
}
impl Scope {
    pub fn local(&mut self, id: Id) {
        self.locals.insert(id, self.depth);
    }
    // Print the frontend telescope rather than its replay encoding. In
    // particular, the trailing family parameters have no source-level names.
    pub fn display(&self, ty: &Term) -> String {
        let Pi(mode, id, name, a, b) = ty else {
            return ty.to_string();
        };
        if *mode == Mode::Explicit
            && name.is_empty()
            && let Some(family) = key(ty)
        {
            return family.to_string();
        }
        let domain = self.display(a);
        let binder = match mode {
            Mode::Implicit if !self.binders.contains_key(id) => format!("{{{name} : {domain}}}"),
            Mode::Implicit | Mode::Evidence if name.is_empty() => format!("?{{{domain}}}"),
            Mode::Implicit | Mode::Evidence => format!("?{{{name} : {domain}}}"),
            Mode::Explicit if !name.is_empty() => format!("({name} : {domain})"),
            Mode::Explicit if matches!(**a, Pi(..)) => format!("({domain})"),
            Mode::Explicit => domain,
        };
        format!("{binder} -> {}", self.display(b))
    }

    pub fn prelude(&self) -> Self {
        Self {
            binders: self.binders.clone(),
            candidates: self.candidates.clone(),
            ..Self::default()
        }
    }
    pub fn enter(&mut self, item: &Item, p: &Program) {
        let (ItemKind::Def(n, _) | ItemKind::Signature(n, _) | ItemKind::Data(n, ..)) = &item.kind;
        self.main = n == "main";
        let module = namespace(n);
        if self.module != module || self.imports.is_empty() {
            self.module = module.into();
            self.imports = p
                .dictionary_imports
                .get(module)
                .cloned()
                .unwrap_or_default();
        }
    }
    pub fn reset(&mut self) {
        self.locals.clear();
        self.pending.clear();
    }
    pub fn register(
        &mut self,
        b: &Binding,
        mut ty: &Term,
        defs: &BTreeMap<String, Term>,
        prelude: bool,
    ) {
        while let Pi(Mode::Implicit, _, _, _, rest) = ty {
            ty = rest;
        }
        if let Some(head) = key(ty)
            && record_family(defs, head.named().0)
        {
            let mut b = b.clone();
            if prelude {
                b.span = None;
            }
            self.candidates
                .entry(head.named().0.into())
                .or_default()
                .push(b);
        }
    }
}

struct Selection {
    term: Term,
    trace: String,
    span: Option<Span>,
}

// Matching writes only to the candidate's private substitution. In particular
// neither a failed prerequisite nor another candidate can solve caller metas.
fn capture(
    env: &Checker,
    pattern: &Term,
    actual: &Term,
    vars: &BTreeSet<Id>,
    subst: &mut BTreeMap<Id, Term>,
) -> bool {
    if let Local(i, _) = pattern
        && vars.contains(i)
    {
        return env.defeq(subst.entry(*i).or_insert_with(|| actual.clone()), actual);
    }
    if let (App(f, xs), App(g, ys)) = (pattern, actual)
        && xs.len() == ys.len()
    {
        return capture(env, f, g, vars, subst)
            && xs
                .iter()
                .zip(ys)
                .all(|(x, y)| capture(env, x, y, vars, subst));
    }
    env.defeq(pattern, actual)
}

impl Checker {
    // A partial record family in a type position denotes its checked explicit
    // telescope, not a large record or an extra universe.
    pub(super) fn family_type(&mut self, e: &Expr) -> Result<Judgment> {
        let (mut v, ty) = self.judge(e, None)?;
        let (args, end) = inductive::peel(ty.clone());
        if !args.is_empty()
            && end == c("Type")
            && args
                .iter()
                .all(|(mode, _, _, a)| *mode == Mode::Explicit && *a == c("Type"))
            && record_family(&self.defs, v.named().0)
        {
            let mut ids = vec![];
            for _ in args {
                let id = self.id();
                ids.push(id);
                v = v.app(Local(id, String::new()));
            }
            for id in ids.into_iter().rev() {
                v = Pi(
                    Mode::Explicit,
                    id,
                    String::new(),
                    Box::new(c("Type")),
                    Box::new(v),
                );
            }
            return Ok((v, c("#Kind")));
        }
        Ok((v, ty))
    }
    pub(super) fn interface_key(&self, ty: &Term) -> Option<Term> {
        key(ty).filter(|k| record_family(&self.defs, k.named().0))
    }
    pub(super) fn dictionary_slot(
        &mut self,
        goal: Term,
        span: Option<Span>,
        origin: Origin,
    ) -> Term {
        let id = self.id();
        let locals = self
            .locals
            .iter()
            .filter(|b| {
                matches!(b.value, Local(i,_) if self.dictionaries.locals.contains_key(&i))
                    && (b.name.is_empty() || self.find(&b.name).is_some_and(|v| v.value == b.value))
            })
            .cloned()
            .collect();
        self.dictionaries.pending.insert(
            id,
            Request {
                goal,
                origin,
                span,
                locals,
            },
        );
        Meta(id)
    }
    fn find_dictionary(
        &self,
        goal: &Term,
        locals: &[Binding],
        stack: &mut Vec<Term>,
        budget: &mut usize,
    ) -> std::result::Result<Selection, String> {
        if stack.contains(goal) {
            return Err(format!("recursive dictionary resolution for {goal}"));
        }
        // Even a non-cyclic prerequisite can grow exponentially, e.g. by
        // duplicating a parameter at every step. Bound its size before search.
        let nodes = std::cell::Cell::new(0);
        if stack.len() >= 32
            || goal.any(&|_| {
                nodes.set(nodes.get() + 1);
                nodes.get() > 4096
            })
        {
            *budget = 0;
            return Err("dictionary search depth or size exceeded".into());
        }
        // Equal rank is an ambiguity, never a source-order tie break.
        let mut levels = BTreeMap::<usize, Vec<&Binding>>::new();
        for b in locals {
            if let Local(id, _) = b.value {
                levels
                    .entry(3 + self.dictionaries.locals[&id])
                    .or_default()
                    .push(b);
            }
        }
        for b in self
            .dictionaries
            .candidates
            .get(goal.named().0)
            .into_iter()
            .flatten()
        {
            let rank = if b.span.is_none() {
                0
            } else if namespace(&b.name) == self.dictionaries.module {
                2
            } else if self.dictionaries.imports.contains(&b.name) {
                1
            } else {
                continue;
            };
            levels.entry(rank).or_default().push(b);
        }
        let mut failures = vec![];
        for mut candidates in levels.into_values().rev() {
            candidates.sort_by_key(|b| &b.name);
            let mut matches = vec![];
            for b in candidates {
                let mut ty = &b.ty;
                let mut params = vec![];
                let mut vars = BTreeSet::new();
                while let Pi(Mode::Implicit, i, _, a, rest) = ty {
                    params.push((*i, a));
                    if !self.dictionaries.binders.contains_key(i) {
                        vars.insert(*i);
                    }
                    ty = rest;
                }
                let Some(pattern) = key(ty) else { continue };
                if pattern.named().0 != goal.named().0 {
                    continue;
                }
                if *budget == 0 {
                    return Err(format!("dictionary search budget exceeded for {goal}"));
                }
                *budget -= 1;
                let mut subst = BTreeMap::new();
                if !capture(self, &pattern, goal, &vars, &mut subst) || subst.len() != vars.len() {
                    continue;
                }
                let mut term = b.value.clone();
                let mut trace = if b.name.is_empty() {
                    format!("parameter {goal}")
                } else {
                    b.name.clone()
                };
                let mut applicable = true;
                for (id, a) in params {
                    let arg = if let Some(x) = subst.get(&id) {
                        x.clone()
                    } else {
                        let mut requirement = key(a).ok_or("invalid prerequisite")?;
                        for (i, v) in &subst {
                            requirement = self.subst(&requirement, *i, v);
                        }
                        stack.push(goal.clone());
                        let found = self.find_dictionary(&requirement, locals, stack, budget);
                        stack.pop();
                        match found {
                            Ok(s) => {
                                trace += &format!(" ({requirement}: {})", s.trace);
                                s.term
                            }
                            Err(reason) if *budget == 0 => return Err(reason),
                            Err(reason) => {
                                failures
                                    .push(format!("{} requires {requirement}: {reason}", b.name));
                                applicable = false;
                                break;
                            }
                        }
                    };
                    term = term.app(arg);
                }
                if applicable {
                    matches.push(Selection {
                        term,
                        trace,
                        span: b.span.clone(),
                    });
                }
            }
            if matches.len() == 1 {
                return Ok(matches.pop().unwrap());
            }
            if !matches.is_empty() {
                let mut names: Vec<_> = matches.into_iter().map(|m| m.trace).collect();
                names.sort();
                return Err(format!(
                    "ambiguous implementation of {goal}: {}; supply an explicit dictionary with ?{{...}}",
                    names.join(", ")
                ));
            }
        }
        failures.sort();
        let details = if failures.is_empty() {
            String::new()
        } else {
            format!(". {}", failures.join("; "))
        };
        Err(format!("no implementation of {goal} is available{details}"))
    }
    pub(super) fn finish_dictionaries(&mut self) -> Result<()> {
        let requests = std::mem::take(&mut self.dictionaries.pending);
        // Legacy bare Build calls may lack any expected type. Never default a
        // generic requirement or infer a constructor by trying implementations.
        for r in requests.values().filter(|r| r.origin == Origin::Legacy) {
            if let ("Monad", [Meta(i)]) = self.zonk(&r.goal).named()
                && !requests.values().any(|q| {
                    q.origin != Origin::Legacy
                        && !(q.origin == Origin::Arrow && self.dictionaries.main)
                        && self.zonk(&q.goal) == self.zonk(&r.goal)
                })
            {
                self.solutions.insert(*i, c("Build"));
            }
        }
        for (id, r) in requests {
            let goal = self.zonk(&r.goal);
            if goal.metas() {
                return Err(Diagnostic::new(
                    r.span,
                    format!(
                        "cannot determine the computation type or dictionary {goal}; add a type annotation"
                    ),
                ));
            }
            let s = self
                .find_dictionary(&goal, &r.locals, &mut vec![], &mut 512)
                .map_err(|msg| Diagnostic::new(r.span.clone(), msg))?;
            if self.collect_info
                && let Some(span) = r.span
            {
                let mut ty = format!("{goal} via {}", s.trace);
                if r.origin == Origin::Arrow
                    && let ("Monad", [m]) = goal.named()
                {
                    ty += &format!("\nbind : {m} a -> (a -> {m} b) -> {m} b");
                }
                self.report.info.push(Info {
                    span,
                    ty,
                    definition: s.span,
                    resolution: true,
                    fields: vec![],
                    suggestions: vec![],
                });
            }
            self.solutions.insert(id, s.term);
        }
        Ok(())
    }
}
