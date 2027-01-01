//! Lexical computational arguments. A slot is a frontend meta, never a proof
//! certificate. Search only constructs applications of already checked names.
use super::*;

pub(super) fn unary(t: &Term) -> bool {
    matches!(t, Pi(Mode::Explicit,_,_,a,b) if **a == c("Type") && **b == c("Type"))
}

// A specialized family has a trailing telescope (a : Type) -> ... -> D m a.
// Keep D m as its nominal search key, without unfolding structural aliases.
fn key_parts(mut ty: &Term) -> Option<(&str, &[Term])> {
    let mut params = vec![];
    while let Pi(Mode::Explicit, i, _, a, b) = ty {
        if **a != c("Type") {
            return None;
        }
        params.push(*i);
        ty = b;
    }
    let (name, args) = ty.named();
    if name.is_empty() || name == records::GADT_ROW {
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
    Some((name, fixed))
}

pub(super) fn key(ty: &Term) -> Option<Term> {
    let (name, args) = key_parts(ty)?;
    Some(call(name, args.iter().cloned()))
}

fn candidate_key(mut ty: &Term) -> Option<(&str, &[Term])> {
    while let Pi(Mode::Implicit, _, _, _, rest) = ty {
        ty = rest;
    }
    key_parts(ty)
}

pub(super) fn record_family(definitions: Bodies<'_>, name: &str) -> bool {
    // Follow aliases only for classification; the search key always keeps
    // the declared head, not the structurally identical underlying record.
    let mut next = name;
    for _ in 0..96 {
        let Some(mut body) = definitions.get(next) else {
            return false;
        };
        while let Lam(_, _, inner) = body {
            body = inner;
        }
        next = body.named().0;
        if next == records::GADT_ROW {
            return true;
        }
    }
    false
}
pub(super) fn namespace(name: &str) -> &str {
    // Dots in lens identifiers are not namespace separators.
    let name = if name.ends_with('_') {
        naktam_syntax::operator::OPERATORS
            .iter()
            .find_map(|op| name.strip_suffix(op.identifier))
            .unwrap_or(name)
    } else {
        name
    };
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
    bindings: BTreeMap<Id, Binding>,
    visible: BTreeSet<Id>,
    named: BTreeMap<String, Id>,
    changes: Vec<(usize, Option<Id>, Option<Id>)>,
    pub depth: usize,
    pending: BTreeMap<Id, Request>,
    candidates: BTreeMap<String, Vec<Binding>>,
    #[cfg(test)]
    pub registrations: BTreeMap<String, String>,
    // Source inductive head -> number of uniform parameters before indices.
    pub inductives: BTreeMap<String, usize>,
    module: String,
    imports: BTreeSet<String>,
    main: bool,
    pub(super) traced_declaration: Option<String>,
}
struct Request {
    goal: Term,
    span: Option<Span>,
    origin: Origin,
    locals: Vec<Id>,
}
#[derive(Clone, Copy, Default, PartialEq)]
pub(super) enum Origin {
    #[default]
    Generic,
    Arrow,
    Legacy,
}
impl Scope {
    // Only an unconstrained argument of the same call can use this hint.
    // A named abstract input still needs its lexical dictionary.
    pub(super) fn configuration(&self, id: Id) -> Option<(Option<&Term>, &Term, bool)> {
        self.pending.values().find_map(|r| match r.goal.named() {
            ("Std.Defaults.Complete", [base, Meta(i), result]) if *i == id => {
                Some((Some(base), result, false))
            }
            ("Std.Defaults.Complete", [Meta(d), _, result]) if *d == id => {
                Some((None, result, false))
            }
            ("Std.Defaults.Deep", [base, Meta(i)]) if *i == id => Some((Some(base), base, true)),
            _ => None,
        })
    }

    pub fn imports(&self, name: &str) -> bool {
        self.imports.contains(name)
    }

    pub fn local(&mut self, id: Id) {
        self.locals.insert(id, self.depth);
    }

    // Track only changes to dictionary visibility. A plain binding can
    // shadow a named candidate; anonymous parameters never shadow each other.
    pub fn push(&mut self, position: usize, b: &Binding) {
        let hidden = self.named.remove(&b.name);
        if let Some(id) = hidden {
            self.visible.remove(&id);
        }
        let added = if let Local(id, _) = b.value
            && self.locals.contains_key(&id)
        {
            self.bindings.insert(id, b.clone());
            self.visible.insert(id);
            if !b.name.is_empty() {
                self.named.insert(b.name.clone(), id);
            }
            Some(id)
        } else {
            None
        };
        if added.is_some() || hidden.is_some() {
            self.changes.push((position, added, hidden));
        }
    }

    pub fn truncate(&mut self, mark: usize) {
        while self.changes.last().is_some_and(|(pos, ..)| *pos >= mark) {
            let (_, added, hidden) = self.changes.pop().unwrap();
            if let Some(id) = added {
                self.visible.remove(&id);
                self.named.remove(&self.bindings[&id].name);
            }
            if let Some(id) = hidden {
                self.visible.insert(id);
                self.named.insert(self.bindings[&id].name.clone(), id);
            }
        }
    }
    // Print the frontend telescope rather than its replay encoding. In
    // particular, the trailing family parameters have no source-level names.
    pub fn display(&self, ty: &Term) -> String {
        let Pi(mode, id, name, a, b) = ty else {
            return ty.to_string();
        };
        // Artifact imports introduce this binder only for replay. Report
        // the source-level entry type unless it depends on the input itself.
        if name == "#inputs" && !b.free(*id) {
            return self.display(b);
        }
        if *mode == Mode::Explicit
            && name.is_empty()
            && let Some(family) = key(ty)
        {
            return family.to_string();
        }
        let domain = self.display(a);
        let binder = match mode {
            Mode::Implicit if !self.binders.contains_key(id) => format!("@{{{name} : {domain}}}"),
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
        if let Some(owner) = &mut self.traced_declaration {
            owner.clone_from(n);
        }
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
        self.truncate(0);
        self.locals.clear();
        self.bindings.clear();
        self.pending.clear();
    }
    // Local annotations and signed definitions have the same possible
    // nominal heads. Retain all such heads, not just the current goal:
    // selecting a candidate may introduce prerequisites of another family.
    pub fn candidate_head<'a>(&self, ty: &'a Term, definitions: Bodies<'_>) -> Option<&'a str> {
        let (head, _) = candidate_key(ty)?;
        (record_family(definitions, head) || self.inductives.contains_key(head)).then_some(head)
    }

    // On failure only, report a directly imported implementation keyed by
    // another copy of the interface. Never search its prerequisites or try
    // to unify its indices. Only the linker knows if the packages match.
    fn missing(&self, goal: &Term) -> Option<naktam_syntax::MissingDictionary> {
        let (expected, args) = goal.named();
        let (_, name) = expected.split_once('.')?;
        let mut alternatives = Vec::new();
        for (head, candidates) in &self.candidates {
            if head == expected || head.split_once('.').is_none_or(|(_, n)| n != name) {
                continue;
            }
            if let Some(b) = candidates.iter().find(|b| {
                self.imports.contains(&b.name)
                    && candidate_key(&b.ty).is_some_and(|(_, fields)| fields == args)
            }) {
                alternatives.push((head.clone(), b.name.clone()));
            }
        }
        (!alternatives.is_empty()).then(|| naktam_syntax::MissingDictionary {
            expected: expected.into(),
            candidates: alternatives,
        })
    }
    pub fn register(&mut self, b: &Binding, ty: &Term, definitions: Bodies<'_>, prelude: bool) {
        if let Some(head) = self.candidate_head(ty, definitions) {
            #[cfg(test)]
            self.registrations.insert(b.name.clone(), head.into());
            let mut b = b.clone();
            if prelude {
                b.span = None;
            }
            self.candidates.entry(head.into()).or_default().push(b);
        }
    }
}

// Missing candidates allow backtracking. Ambiguity and exhausted resources
// must not make another candidate win by accident.
enum Failure {
    // Keep failed child goals on this branch only. A later successful
    // candidate discards them without scanning unrelated interfaces.
    Missing(String, Vec<Term>),
    Fatal(String),
}

enum Rejection {
    Arity,
    Argument(usize),
    Undetermined,
}

struct Selection {
    term: Term,
    // Inferred from known indices and fully resolved prerequisites.
    output: Option<Term>,
    provider: Dictionary,
}

/// Search priority, lowest first. A deeper local wins over an outer one.
/// Keep the actual winning tier rather than guessing it from a source path.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DictionaryScope {
    Constructor,
    Prelude,
    Import,
    Module,
    Local(usize),
}

/// The winning application, with its prerequisite searches in binder order.
/// Spans refer to the linked program; a prelude binding has no source span.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dictionary {
    pub name: String,
    pub scope: DictionaryScope,
    pub definition: Option<Span>,
    pub prerequisites: Vec<Resolution>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Resolution {
    pub goal: String,
    pub provider: Dictionary,
}

/// A source request, distinct from the nested goals a provider introduces.
/// The declaration is the linked name, not a line number or checkout path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolutionSite {
    pub declaration: String,
    pub span: Span,
    pub resolution: Resolution,
}

// Preserve the compact explanation used by hovers and ambiguity errors.
impl std::fmt::Display for Dictionary {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.name)?;
        for child in &self.prerequisites {
            write!(f, " ({}: {})", child.goal, child.provider)?;
        }
        Ok(())
    }
}

// Both a prerequisite and a synthesized result can double at each level
// of a non-cyclic search. Bound both directions of the traversal.
fn oversized(term: &Term) -> bool {
    let nodes = std::cell::Cell::new(0);
    term.any(&|_| {
        nodes.set(nodes.get() + 1);
        nodes.get() > 4096
    })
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
    // A compact literal has no element-type argument. As in pattern
    // matching, expose one constructor and match only the value fields.
    if let List(xs) = actual
        && let (naktam_core::compact::CONS, [_, head, tail]) = pattern.named()
        && let Some((x, rest)) = xs.split_first()
    {
        return capture(env, head, x, vars, subst)
            && capture(env, tail, &List(rest.to_vec()), vars, subst);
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
            && record_family(Bodies::new(self), v.named().0)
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
        key(ty).filter(|k| {
            record_family(Bodies::new(self), k.named().0)
                || (!matches!(ty, Pi(..)) && self.dictionaries.inductives.contains_key(k.named().0))
        })
    }
    pub(super) fn dictionary_slot(
        &mut self,
        goal: Term,
        span: Option<Span>,
        origin: Origin,
    ) -> Term {
        let id = self.id();
        let locals = self.dictionaries.visible.iter().copied().collect();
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
    // A known index can determine one uniform type parameter, e.g.
    // Path "name" ?a (Cell "name" Text r). Never guess a label, an index,
    // a type constructor, or any argument of an ordinary record dictionary.
    fn indexed_output<'a>(&self, goal: &'a Term) -> Option<(usize, &'a Term)> {
        let (name, args) = goal.named();
        let uniform = *self.dictionaries.inductives.get(name)?;
        if uniform >= args.len() {
            return None;
        }
        let mut output = None;
        for (pos, arg) in args.iter().enumerate() {
            if !arg.metas() {
                continue;
            }
            // A later consumer may have already constrained the result
            // (e.g. List ?a). Infer the whole parameter from the indices,
            // then unify with that constraint only after unique selection.
            // The inferred uniform parameter can occur inside a type
            // constructor (Ref a, Build (List a), ...). The candidate's
            // fully known indices determine that complete parameter below.
            if pos >= uniform || output.is_some() {
                return None;
            }
            output = Some((pos, arg));
        }
        output
    }

    fn candidates<'a>(
        &'a self,
        goal: &Term,
        locals: &[Id],
    ) -> Vec<(DictionaryScope, Vec<&'a Binding>)> {
        // Equal rank is an ambiguity, never a source-order tie break.
        let mut levels = BTreeMap::<DictionaryScope, Vec<&Binding>>::new();
        for id in locals {
            levels
                .entry(DictionaryScope::Local(self.dictionaries.locals[id]))
                .or_default()
                .push(&self.dictionaries.bindings[id]);
        }
        for b in self
            .dictionaries
            .candidates
            .get(goal.named().0)
            .into_iter()
            .flatten()
        {
            let rank = if b.span.is_none() {
                DictionaryScope::Prelude
            } else if namespace(&b.name) == self.dictionaries.module {
                DictionaryScope::Module
            } else if self.dictionaries.imports.contains(&b.name) {
                DictionaryScope::Import
            } else {
                continue;
            };
            levels.entry(rank).or_default().push(b);
        }
        let (family, args) = goal.named();
        // Fall back to visible indexed constructors only. A payload (even a
        // proof) must be provided by a definition, never invented by search.
        if self
            .dictionaries
            .inductives
            .get(family)
            .is_some_and(|n| *n < args.len())
        {
            for name in self.family_branches(family).unwrap() {
                if (namespace(name) == self.dictionaries.module
                    || self.dictionaries.imports.contains(name))
                    && !self
                        .constructor_slots(name)
                        .unwrap()
                        .contains(&naktam_kernel::Slot::Plain)
                {
                    levels
                        .entry(DictionaryScope::Constructor)
                        .or_default()
                        .push(&self.globals[name]);
                }
            }
        }
        levels.into_iter().rev().collect()
    }

    // Match known arguments only. A parameter still missing from a compound
    // output must be determined by an indexed prerequisite, never by guessing
    // an implementation from the caller's expected result.
    fn match_candidate(
        &self,
        fields: &[Term],
        args: &[Term],
        vars: &BTreeSet<Id>,
        output: Option<(usize, &Term)>,
    ) -> std::result::Result<BTreeMap<Id, Term>, Rejection> {
        let mut subst = BTreeMap::new();
        if fields.len() != args.len() {
            return Err(Rejection::Arity);
        }
        for (pos, (p, x)) in fields.iter().zip(args).enumerate() {
            if output.is_some_and(|(i, _)| i == pos) {
                continue;
            }
            if !capture(self, p, x, vars, &mut subst) {
                return Err(Rejection::Argument(pos));
            }
        }
        for id in vars {
            if !subst.contains_key(id) && !output.is_some_and(|(pos, _)| fields[pos].free(*id)) {
                return Err(Rejection::Undetermined);
            }
        }
        Ok(subst)
    }

    // A prerequisite may determine one of the candidate's still unknown
    // type parameters. Use its binder ID as a private search placeholder;
    // no caller meta is solved until a unique candidate wins.
    fn prerequisite(
        &self,
        mut goal: Term,
        vars: &BTreeSet<Id>,
        subst: &BTreeMap<Id, Term>,
    ) -> Option<(Term, Option<(usize, Id)>)> {
        for i in vars {
            if goal.free(*i) {
                goal = self.subst(&goal, *i, subst.get(i).unwrap_or(&Meta(*i)));
            }
        }
        // Do not invert compound patterns or guess indices. Only a single
        // bare uniform output can be filled by the child search.
        let output = match self.indexed_output(&goal) {
            Some((pos, Meta(i))) => Some((pos, *i)),
            _ if goal.metas() => return None,
            _ => None,
        };
        Some((goal, output))
    }

    fn find_dictionary(
        &self,
        goal: &Term,
        locals: &[Id],
        stack: &mut Vec<Term>,
        budget: &mut usize,
    ) -> std::result::Result<Selection, Failure> {
        if stack.contains(goal) {
            return Err(Failure::Missing(
                format!("recursive dictionary resolution for {goal}"),
                vec![],
            ));
        }
        if stack.len() >= 32 || oversized(goal) {
            return Err(Failure::Fatal(
                "dictionary search depth or size exceeded".into(),
            ));
        }
        let output = self.indexed_output(goal);
        let mut failures = vec![];
        let mut missing_goals = vec![];
        // Keep near misses separate from failed prerequisites. Only format
        // them if all priority levels fail to find a viable implementation.
        let mut rejected = Vec::new();
        let mut omitted = 0;
        for (scope, mut candidates) in self.candidates(goal, locals) {
            candidates.sort_by_key(|b| &b.name);
            let mut matches = vec![];
            'candidate: for b in candidates {
                #[cfg(test)]
                if let Const(name) = &b.value {
                    naktam_kernel::testing::candidate(name);
                }
                let mut ty = &b.ty;
                let mut params = vec![];
                let mut vars = BTreeSet::new();
                let constructor =
                    matches!(&b.value, Const(n) if self.constructor_slots(n).is_some());
                while let Pi(mode, i, _, a, rest) = ty {
                    if *mode != Mode::Implicit && !constructor {
                        break;
                    }
                    params.push((*i, a));
                    if *mode == Mode::Implicit && !self.dictionaries.binders.contains_key(i) {
                        vars.insert(*i);
                    }
                    ty = rest;
                }
                let Some(pattern) = key(ty) else { continue };
                if pattern.named().0 != goal.named().0 {
                    continue;
                }
                if *budget == 0 {
                    return Err(Failure::Fatal(format!(
                        "dictionary search budget exceeded for {goal}"
                    )));
                }
                *budget -= 1;
                let mut subst =
                    match self.match_candidate(pattern.named().1, goal.named().1, &vars, output) {
                        Ok(selection) => selection,
                        Err(reason) => {
                            if self.verbose_diagnostics || rejected.len() < 4 {
                                rejected.push((&b.name, pattern, reason));
                            } else {
                                omitted += 1;
                            }
                            continue;
                        }
                    };
                // An earlier type argument may depend on a later dictionary.
                // Assemble the application only after all its arguments are known.
                let mut arguments = Vec::with_capacity(params.len());
                let mut prerequisites = Vec::new();
                for (id, a) in params {
                    if vars.contains(&id) {
                        if !subst.contains_key(&id) && **a != c("Type") {
                            continue 'candidate;
                        }
                        arguments.push((id, None));
                        continue;
                    }
                    let goal_key =
                        key(a).ok_or_else(|| Failure::Fatal("invalid prerequisite".into()))?;
                    let Some((mut requirement, missing)) =
                        self.prerequisite(goal_key, &vars, &subst)
                    else {
                        continue 'candidate;
                    };
                    stack.push(goal.clone());
                    let found = self.find_dictionary(&requirement, locals, stack, budget);
                    stack.pop();
                    match found {
                        Ok(s) => {
                            if let (Some((pos, i)), Some(t)) = (missing, s.output) {
                                // Show the unique child's output, not its private
                                // search placeholder. Do not solve a caller meta.
                                if let App(_, args) = &mut requirement {
                                    args[pos] = t.clone();
                                }
                                subst.insert(i, t);
                            }
                            prerequisites.push(Resolution {
                                goal: requirement.to_string(),
                                provider: s.provider,
                            });
                            arguments.push((id, Some(s.term)));
                        }
                        Err(reason @ Failure::Fatal(_)) => return Err(reason),
                        Err(Failure::Missing(reason, children)) => {
                            failures.push(format!("{} requires {requirement}: {reason}", b.name));
                            missing_goals.push(requirement);
                            missing_goals.extend(children);
                            continue 'candidate;
                        }
                    }
                }
                if subst.len() != vars.len() {
                    continue;
                }
                let inferred = output.map(|(pos, _)| {
                    let mut ty = pattern.named().1[pos].clone();
                    for (i, v) in &subst {
                        ty = self.subst(&ty, *i, v);
                    }
                    ty
                });
                if inferred.as_ref().is_some_and(oversized) {
                    return Err(Failure::Fatal("dictionary result size exceeded".into()));
                }
                let mut term = b.value.clone();
                for (id, evidence) in arguments {
                    term = term.app(evidence.unwrap_or_else(|| subst[&id].clone()));
                }
                matches.push(Selection {
                    term,
                    output: inferred,
                    provider: Dictionary {
                        scope,
                        name: if b.name.is_empty() {
                            format!("parameter {goal}")
                        } else {
                            b.name.clone()
                        },
                        definition: b.span.clone(),
                        prerequisites,
                    },
                });
            }
            if matches.len() == 1 {
                return Ok(matches.pop().unwrap());
            }
            if !matches.is_empty() {
                let mut names: Vec<_> = matches
                    .into_iter()
                    .map(|m| m.provider.to_string())
                    .collect();
                names.sort();
                return Err(Failure::Fatal(format!(
                    "ambiguous implementation of {goal}: {}; supply an explicit dictionary with ?{{...}}",
                    names.join(", ")
                )));
            }
        }
        failures.sort();
        for (name, pattern, reason) in rejected {
            let label = if name.is_empty() { "parameter" } else { name };
            let reason = match reason {
                Rejection::Arity => "different number of arguments".into(),
                Rejection::Argument(pos) => format!("argument {} does not match", pos + 1),
                Rejection::Undetermined => "cannot determine all parameters".into(),
            };
            failures.push(format!(
                "{label} provides {}: {reason}",
                self.diagnostic_term(&pattern)
            ));
        }
        if omitted > 0 {
            failures.push(format!(
                "{omitted} more rejected candidates (check --verbose)"
            ));
        }
        let details = if failures.is_empty() {
            String::new()
        } else {
            format!(". {}", failures.join("; "))
        };
        Err(Failure::Missing(
            format!("no implementation of {goal} is available{details}"),
            missing_goals,
        ))
    }
    // A result may itself be needed as a function or a record before
    // end-of-item search. Only force the request determining that result.
    pub(super) fn infer_indexed_result(&mut self, ty: &Term, slots: &[Id]) -> Result<()> {
        if slots.is_empty() {
            return Ok(());
        }
        // The caller may need a field of a result nested in a computation
        // before the continuation has been checked.
        let result = self.zonk(ty);
        for slot in slots {
            if let Some(r) = self.dictionaries.pending.get(slot)
                && let Some((_, Meta(id))) = self.indexed_output(&self.zonk(&r.goal))
                && result.any(&|t| matches!(t, Meta(i) if i == id))
            {
                let r = self.dictionaries.pending.remove(slot).unwrap();
                self.resolve_dictionary(*slot, r)?;
            }
        }
        Ok(())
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
                self.assign(*i, c("Build"));
            }
        }
        for (id, r) in requests {
            self.resolve_dictionary(id, r)?;
        }
        Ok(())
    }
    fn resolve_dictionary(&mut self, id: Id, r: Request) -> Result<()> {
        let mut goal = self.zonk(&r.goal);
        if let Some(adapter) = self.completion_adapter(&goal, r.span.clone())? {
            self.assign(id, adapter);
            return Ok(());
        }
        if let ("Std.Build.Adapter", [row]) = goal.named()
            && self.nf(row).named().0 == records::GADT_ROW
        {
            let adapter = self.recipe_adapter(row, r.span)?;
            self.assign(id, adapter);
            return Ok(());
        }
        let output = self.indexed_output(&goal);
        if goal.metas() && output.is_none() {
            return Err(Diagnostic::new(
                r.span,
                format!(
                    "cannot determine the computation type or dictionary {}; add a type annotation{}",
                    self.diagnostic_term(&goal),
                    self.implicit_details(&[&goal])
                ),
            ));
        }
        let s = self
            .find_dictionary(&goal, &r.locals, &mut vec![], &mut 512)
            .map_err(|failure| match failure {
                Failure::Missing(msg, children) => {
                    let mut error = Diagnostic::new(r.span.clone(), msg);
                    error.missing_dictionaries = std::iter::once(&goal)
                        .chain(&children)
                        .filter_map(|g| self.dictionaries.missing(g))
                        .collect();
                    error
                }
                Failure::Fatal(msg) => Diagnostic::new(r.span.clone(), msg),
            })?;
        if let Some((_, expected)) = output {
            let Some(t) = s.output else {
                return Err(Diagnostic::new(r.span, format!("cannot determine {goal}")));
            };
            if t.metas() || !self.unify(expected, &t) {
                return Err(Diagnostic::new(
                    r.span,
                    format!("invalid inferred type for {goal}"),
                ));
            }
            goal = self.zonk(&goal);
        }
        if self.collect_info
            && let Some(span) = r.span
        {
            let mut ty = format!("{goal} via {}", s.provider);
            if r.origin == Origin::Arrow
                && let ("Monad", [m]) = goal.named()
            {
                ty += &format!("\nbind : {m} a -> (a -> {m} b) -> {m} b");
            }
            self.report.info.push(Info {
                span,
                definition: s.provider.definition,
                resolution: true,
                display: self.displays.share(InfoDisplay {
                    ty,
                    fields: vec![],
                    suggestions: vec![],
                }),
            });
        } else if let Some(owner) = &self.dictionaries.traced_declaration
            && let Some(span) = r.span
        {
            self.report.resolutions.push(ResolutionSite {
                declaration: owner.clone(),
                span,
                resolution: Resolution {
                    goal: goal.to_string(),
                    provider: s.provider,
                },
            });
        }
        self.assign(id, s.term);
        Ok(())
    }
}
