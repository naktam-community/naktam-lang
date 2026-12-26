//! Describe only checked references, never paths guessed from literal strings.
use super::{Edge, Export, Ref, Verified, edge, lower, parts};
use anyhow::Result;
use naktam_eval::{ContextText, Part, PersistenceExecution};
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
        if label == "exports"
            && let Some(request) = &graph.deferred
        {
            writeln!(
                report,
                "exports: deferred\n  value dependencies: {request:?}"
            )?;
            continue;
        }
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
    for group in &graph.independent {
        let names = group
            .iter()
            .map(|&i| producer(&Ref::Node(i)))
            .collect::<Vec<_>>();
        writeln!(report, "independent producers: {}", names.join(", "))?;
    }
    let describe = |text: &ContextText| {
        let mut s = String::new();
        for part in text {
            match part {
                Part::Literal(t) => s.push_str(t),
                Part::Store(k) => s.push_str(&format!("<store {k}>")),
                Part::Producer(r) => s.push_str(&format!("<{}>", producer(r))),
                Part::Deferred { input, name } => s.push_str(&format!("<deferred {input}^{name}>")),
                Part::Output(r) => s.push_str(&format!("<{}^out>", producer(r))),
                Part::Named { drv, name } => s.push_str(&format!("<{}^{name}>", producer(drv))),
            }
        }
        // The exact Nix output placeholder is substituted in these slots
        // during realization. Never infer dependencies from path-like text.
        let mut s = s.replace(
            "/1rz4g4znpzjwh1xymhjpm42vipw92pr73vdgl6xs1hycac8kf2n9",
            "<out>",
        );
        // Keep full payloads in graph JSON, not in the operation summary.
        if let Some((i, _)) = s.char_indices().nth(100) {
            s.truncate(i);
            s.push('…');
        }
        s
    };
    for (i, d) in graph.nodes.iter().chain(&graph.generator).enumerate() {
        writeln!(report, "#{i} {} ({})", d.name, d.system)?;
        if let Some(native) = &d.native
            && native.generator
        {
            writeln!(
                report,
                "  native generator (builder-rpc-v0); dependencies determined during realization"
            )?;
            for site in &native.persistence_sites {
                writeln!(report, "  persist: {}", site.job)?;
                writeln!(report, "    result: {}", site.result)?;
                match &site.execution {
                    PersistenceExecution::Worker {
                        slot,
                        explicit,
                        captures,
                        restores_reader,
                    } => {
                        let kind = if *explicit { "explicit" } else { "inferred" };
                        writeln!(report, "    execution: independent worker #{slot} ({kind})")?;
                        let types = if captures.is_empty() {
                            "none".into()
                        } else {
                            captures.join(", ")
                        };
                        writeln!(report, "    captures: {types}")?;
                        if *restores_reader {
                            writeln!(report, "    input reader: preserved")?;
                        }
                    }
                    PersistenceExecution::Writer => {
                        writeln!(report, "    execution: payload writer (pure value)")?;
                    }
                    PersistenceExecution::Checked(reason) => {
                        writeln!(report, "    execution: checked fallback")?;
                        writeln!(report, "    reason: {reason}")?;
                    }
                }
            }
        }
        if let Some(program) = &d.published {
            writeln!(report, "  native executable: argv {:?}", program.args)?;
        }
        if let Some(codec) = d.persistence {
            writeln!(report, "  persistence: {codec} (native)")?;
        }
        if let Some(workspace) = &d.workspace {
            writeln!(report, "  workspace: {} -> {}", d.system, workspace.result)?;
            if let Some(path) = d.env.get("PATH") {
                writeln!(report, "    tool search: {:?}", describe(path))?;
            }
            for operation in &workspace.operations {
                let args = operation.arguments.iter().map(describe).collect::<Vec<_>>();
                write!(report, "    {} {args:?}", operation.op)?;
                if !operation.bindings.is_empty() {
                    let bindings = operation.bindings.iter().map(describe).collect::<Vec<_>>();
                    write!(report, " env={bindings:?}")?;
                }
                writeln!(report)?;
            }
            if workspace.deferred {
                writeln!(report, "    continuation determined during realization")?;
            }
        }
        let mut sources = BTreeSet::new();
        let mut drvs: BTreeMap<_, BTreeSet<_>> = BTreeMap::new();
        for dependency in parts(d).filter_map(edge) {
            match dependency {
                Edge::Deferred(k, name) => {
                    writeln!(report, "  deferred selection: input {k}^{name}")?
                }
                Edge::Source(key) => {
                    sources.insert(key);
                }
                Edge::Producer(r, Some(name)) => {
                    drvs.entry(producer(r)).or_default().insert(name);
                }
                Edge::Producer(r, None) => {
                    writeln!(report, "  producer: {}", producer(r))?;
                }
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
