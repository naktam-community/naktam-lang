//! Explanations follow occurrences in one checked construction. Two producers
//! with identical names or even identical recipes need not be the same node.
use super::{Construction, Fact, Recipe, Target, describe};
use anyhow::{Context, Result, bail, ensure};
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
};

#[derive(Clone, Copy, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Relation {
    SameObject,
    Direct,
    Transitive,
    NoPath,
    Unresolved,
}

#[derive(Serialize, Clone)]
pub struct Origin<'a> {
    pub field: &'a str,
    pub reference: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub operation: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub context: Option<String>,
}

#[derive(Serialize, Clone)]
pub struct Step<'a> {
    pub dependency: String,
    pub uses: Vec<Origin<'a>>,
}

#[derive(Serialize)]
pub struct Explanation<'a> {
    pub export: &'a str,
    pub dependency: &'a str,
    pub status: Relation,
    pub paths: Vec<Vec<Step<'a>>>,
    // These are prerequisites of discovery, NOT of the unknown export.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub generator_paths: Vec<Vec<Step<'a>>>,
    #[serde(skip)]
    all: bool,
}

#[derive(Serialize)]
pub struct Dependents<'a> {
    pub dependency: &'a str,
    pub exports: BTreeMap<&'a str, Relation>,
    pub unresolved: bool,
}

impl fmt::Display for Dependents<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "dependents of {}:", self.dependency)?;
        if self.unresolved {
            return writeln!(f, "  unresolved until realization");
        }
        if self.exports.is_empty() {
            return writeln!(f, "  no known dependent exports");
        }
        for (key, relation) in &self.exports {
            let label = match relation {
                Relation::Direct => "direct",
                Relation::Transitive => "transitive",
                _ => unreachable!(),
            };
            writeln!(f, "  {key}: {label}")?;
        }
        Ok(())
    }
}

// Keep the literal prefix/suffix of the referenced part, not a rendered
// store path. Adjacent literals were already coalesced during analysis.
fn context(recipe: &Recipe, slot: usize) -> Option<String> {
    let field = &recipe.fields[slot].0;
    let literal = |index| match recipe.fields.get(index) {
        Some((key, Fact::Literal(s))) if key == field => s.as_str(),
        _ => "",
    };
    let before = slot.checked_sub(1).map(literal).unwrap_or_default();
    let after = literal(slot + 1);
    (!before.is_empty() || !after.is_empty()).then(|| format!("{before}<ref>{after}"))
}

struct Goal<'a> {
    target: Target,
    // Asking about a whole producer accepts any selection on it. Asking
    // about a selected Store must not match a sibling output or a bare Drv.
    export: Option<(&'a str, &'a Fact)>,
}

impl Goal<'_> {
    fn matches(&self, t: &Target, fact: &Fact) -> bool {
        self.target == *t
            && self
                .export
                .is_none_or(|(_, wanted)| !matches!(wanted, Fact::Output(_)) || wanted == fact)
    }
}

struct Route<'a> {
    next: Option<usize>,
    distance: usize,
    step: Step<'a>,
}

impl Construction {
    /// Compute reachability once for the entire catalog. Do not enumerate
    /// paths, and do not mistake aliases or discovery inputs for dependents.
    pub fn dependents<'a>(&'a self, dependency: &'a str) -> Result<Dependents<'a>> {
        let mut result = Dependents {
            dependency,
            exports: BTreeMap::new(),
            unresolved: self.generator.is_some(),
        };
        let Some(goal) = self.goal(dependency)? else {
            return Ok(result);
        };
        if result.unresolved {
            return Ok(result);
        }
        let mut reach: Vec<Option<Relation>> = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            let mut relation = None;
            for (slot, target) in &node.body.links {
                if goal.matches(target, &node.body.fields[*slot].1) {
                    relation = Some(Relation::Direct);
                    break;
                }
                if let Target::Node(i) = target
                    && reach[*i].is_some()
                {
                    relation = Some(Relation::Transitive);
                }
            }
            reach.push(relation);
        }
        for (key, r) in &self.exports {
            let (slot, t) = &r.links[0];
            let kind = &r.fields[*slot].1;
            if goal.matches(t, kind) {
                if !goal.export.is_some_and(|(_, other)| other == kind) {
                    result.exports.insert(key, Relation::Direct);
                }
            } else if let Target::Node(i) = t
                && let Some(relation) = reach[*i]
            {
                result.exports.insert(key, relation);
            }
        }
        Ok(result)
    }

    fn goal(&self, name: &str) -> Result<Option<Goal<'_>>> {
        if let Some(k) = name.strip_prefix("input:") {
            ensure!(self.inputs.contains_key(k), "unknown input `{k}`");
            return Ok(Some(Goal {
                target: Target::Input(k.into()),
                export: None,
            }));
        }
        if let Some(index) = name.strip_prefix("node:") {
            let i = index.parse().context("expected node:N from inspect")?;
            ensure!(i < self.nodes.len(), "unknown producer #{i}");
            return Ok(Some(Goal {
                target: Target::Node(i),
                export: None,
            }));
        }
        let key = name.strip_prefix("export:").unwrap_or(name);
        if let Some((key, r)) = self.exports.get_key_value(key) {
            let (slot, t) = &r.links[0];
            let kind = &r.fields[*slot].1;
            return Ok(Some(Goal {
                target: t.clone(),
                export: Some((key, kind)),
            }));
        }
        if self.inputs.contains_key(name) && !name.starts_with("export:") {
            return Ok(Some(Goal {
                target: Target::Input(name.into()),
                export: None,
            }));
        }
        if self.generator.is_some() {
            return Ok(None);
        }
        bail!("unknown dependency `{name}`; expected an export, input:KEY or node:N")
    }

    /// The validated graph is in dependency order. Compute shortest distances
    /// bottom-up and retain only edges that lead to the requested target.
    /// Repeated uses of one producer are evidence, not a product of paths.
    fn routes<'a>(
        &'a self,
        goal: &Goal<'_>,
        recipes: impl IntoIterator<Item = &'a Recipe>,
        known: &[Vec<Route<'a>>],
        all: bool,
    ) -> Vec<Route<'a>> {
        let mut routes: Vec<Route<'a>> = Vec::new();
        let mut positions = BTreeMap::new();
        for recipe in recipes {
            for (slot, t) in &recipe.links {
                let (field, kind) = &recipe.fields[*slot];
                let (next, distance) = if goal.matches(t, kind) {
                    (None, 1)
                } else if let Target::Node(i) = t
                    && let Some(route) = known[*i].first()
                {
                    (Some(*i), 1 + route.distance)
                } else {
                    continue;
                };
                let (index, first_kind) = *positions.entry(t).or_insert_with(|| {
                    routes.push(Route {
                        next,
                        distance,
                        step: Step {
                            dependency: String::new(),
                            uses: Vec::new(),
                        },
                    });
                    (routes.len() - 1, kind)
                });
                let step = &mut routes[index].step;
                // Grouped uses of different outputs need a producer label,
                // not an alias for whichever output was encountered first.
                if step.uses.is_empty() || first_kind != kind {
                    let selection = if first_kind == kind { kind } else { &Fact::Drv };
                    step.dependency = match (t, goal.export) {
                        (_, Some((key, _))) if next.is_none() => key.to_owned(),
                        (Target::Input(k), _) => format!("input:{k}"),
                        (Target::Node(i), _) => self
                            .alias(*i, selection)
                            .map(str::to_owned)
                            .unwrap_or_else(|| format!("#{i} {}", self.nodes[*i].name)),
                    };
                }
                step.uses.push(Origin {
                    field,
                    reference: describe(kind),
                    context: context(recipe, *slot),
                    operation: recipe.operations.get(slot).map(String::as_str),
                });
            }
        }
        routes.sort_by_key(|r| r.distance);
        if !all {
            routes.truncate(1);
        }
        routes
    }

    pub fn why<'a>(
        &'a self,
        export: &'a str,
        dependency: &'a str,
        all: bool,
    ) -> Result<Explanation<'a>> {
        let mut result = Explanation {
            export,
            dependency,
            status: Relation::Unresolved,
            paths: vec![],
            generator_paths: vec![],
            all,
        };
        let Some(goal) = self.goal(dependency)? else {
            return Ok(result);
        };
        let root = if self.generator.is_some() {
            None
        } else {
            let r = self
                .exports
                .get(export)
                .with_context(|| format!("unknown export `{export}`"))?;
            let (slot, t) = &r.links[0];
            let fact = &r.fields[*slot].1;
            if goal.matches(t, fact) {
                // Identical exports are aliases. Forwarding an input or
                // selecting from the requested Drv is an actual reference.
                if goal.export.is_some_and(|(_, other)| other == fact) {
                    result.status = Relation::SameObject;
                } else {
                    let steps = self.routes(&goal, [r], &[], all);
                    result
                        .paths
                        .push(steps.into_iter().map(|r| r.step).collect());
                    result.status = Relation::Direct;
                }
                return Ok(result);
            }
            let Target::Node(i) = t else {
                result.status = Relation::NoPath;
                return Ok(result);
            };
            Some(*i)
        };
        let mut known = Vec::new();
        for node in self
            .nodes
            .iter()
            .take(root.map_or(self.nodes.len(), |i| i + 1))
        {
            known.push(self.routes(&goal, [&node.body], &known, all));
        }
        let start = if let Some(i) = root {
            i
        } else {
            let recipes = self.frontier.iter().chain(&self.generator);
            known.push(self.routes(&goal, recipes, &known, all));
            self.nodes.len()
        };
        let paths = if root.is_some() {
            &mut result.paths
        } else {
            &mut result.generator_paths
        };
        // Iterative DFS avoids recursion on long chains. Only --all can
        // expand diamonds, and only when they actually reach the target.
        let mut pending = vec![(start, 0)];
        let mut path = Vec::new();
        while let Some((i, j)) = pending.pop() {
            path.truncate(pending.len());
            let Some(route) = known[i].get(j) else {
                continue;
            };
            pending.push((i, j + 1));
            path.push(route.step.clone());
            if let Some(next) = route.next {
                pending.push((next, 0));
            } else {
                paths.push(path.clone());
            }
        }
        if root.is_some() {
            result.status = match result.paths.first() {
                None => Relation::NoPath,
                Some(path) if path.len() == 1 => Relation::Direct,
                Some(_) => Relation::Transitive,
            };
        }
        Ok(result)
    }
}

impl fmt::Display for Explanation<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let relation = match self.status {
            Relation::NoPath => "no known construction path",
            Relation::SameObject => "same object",
            Relation::Direct => "direct construction dependency",
            Relation::Transitive => "transitive construction dependency",
            Relation::Unresolved => "unresolved until realization",
        };
        writeln!(f, "{} → {}: {relation}", self.export, self.dependency)?;
        for path in self.paths.iter().chain(&self.generator_paths) {
            let start = if self.generator_paths.is_empty() {
                self.export
            } else {
                "generator"
            };
            if path.len() > 1 || !self.generator_paths.is_empty() {
                write!(f, "  {start}")?;
                for step in path {
                    write!(f, " → {}", step.dependency)?;
                }
                writeln!(f)?;
            }
            for step in path {
                let mut seen = BTreeSet::new();
                for site in &step.uses {
                    if !self.all && !seen.insert(&site.reference) {
                        continue;
                    }
                    write!(
                        f,
                        "    {}: {} at {}",
                        step.dependency, site.reference, site.field
                    )?;
                    if let Some(op) = site.operation {
                        write!(f, " ({op})")?;
                    }
                    if let Some(context) = &site.context {
                        write!(f, " {context:?}")?;
                    }
                    writeln!(f)?;
                }
                if !self.all && step.uses.len() > seen.len() {
                    writeln!(
                        f,
                        "    {} more reference sites (use --all)",
                        step.uses.len() - seen.len()
                    )?;
                }
            }
        }
        Ok(())
    }
}
