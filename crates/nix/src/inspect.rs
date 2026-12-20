//! Describe only checked references, never paths guessed from literal strings.
use super::{Edge, Export, Ref, Verified, edge, lower, parts};
use anyhow::Result;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
};

pub fn inspect(program: &Verified) -> Result<String> {
    let graph = lower(program)?;
    let mut report = String::new();
    let producer = |r: &Ref| match r {
        Ref::Input(k) => format!("input {k}"),
        Ref::Node(i) => format!("#{i} {}", graph.nodes[*i].name),
    };
    for (label, objects) in [("inputs", &graph.inputs), ("exports", &graph.outputs)] {
        writeln!(report, "{label}:")?;
        for (key, object) in objects {
            let description = match object {
                Export::Drv(r) => format!("Drv {}", producer(r)),
                Export::Selected { drv, name } => format!("Store {}^{name}", producer(drv)),
                Export::Store(k) => format!("Store input {k}"),
            };
            writeln!(report, "  {key}: {description}")?;
        }
    }
    for (i, d) in graph.nodes.iter().enumerate() {
        writeln!(report, "#{i} {} ({})", d.name, d.system)?;
        let mut sources = BTreeSet::new();
        let mut drvs: BTreeMap<_, BTreeSet<_>> = BTreeMap::new();
        for dependency in parts(d).filter_map(edge) {
            match dependency {
                Edge::Source(key) => {
                    sources.insert(key);
                }
                Edge::Producer(r, Some(name)) => {
                    drvs.entry(producer(r)).or_default().insert(name);
                }
                Edge::Producer(_, None) => unreachable!("text references always select an output"),
            }
        }
        for source in sources {
            writeln!(report, "  source: {source}")?;
        }
        for (key, names) in drvs {
            writeln!(
                report,
                "  dependency: {key} ({})",
                names.into_iter().collect::<Vec<_>>().join(", ")
            )?;
        }
        writeln!(report, "  outputs: {}", d.outputs.join(", "))?;
    }
    Ok(report)
}
