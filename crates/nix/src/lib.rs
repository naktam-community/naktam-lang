use anyhow::{Context, Result, ensure};
use naktam_eval::{ContextText, Graph, Part, Ref};
use naktam_verify::Verified;
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    io::Write,
    process::{Command, Stdio},
};

mod emit;
pub use emit::emit;

pub fn lower(program: &Verified) -> Result<Graph> {
    let g = naktam_eval::graph(program)?;
    ensure!(!g.outputs.is_empty(), "empty package collection");
    for (i, d) in g.nodes.iter().enumerate() {
        ensure!(
            !d.name.is_empty()
                && d.name.len() <= 211
                && !d.name.starts_with('.')
                && !d.name.ends_with(".drv")
                && d.name
                    .bytes()
                    .all(|c| c.is_ascii_alphanumeric() || b"+-._?=".contains(&c)),
            "invalid derivation name: {}",
            d.name
        );
        ensure!(
            !d.system.is_empty() && !d.system.contains('\0'),
            "invalid system"
        );
        ensure!(
            d.builder
                .iter()
                .any(|t| !matches!(t,Part::Literal(s) if s.is_empty())),
            "empty builder"
        );
        for part in std::iter::once(&d.builder)
            .chain(&d.args)
            .chain(d.env.values())
            .flatten()
        {
            match part {
                Part::Literal(s) => ensure!(!s.contains('\0'), "NUL in argument"),
                Part::Output(Ref::Node(n)) => ensure!(*n < i, "not in dependency order"),
                Part::Output(Ref::Input(k)) => {
                    ensure!(program.program().keys.contains(k), "unknown input {k}")
                }
            }
        }
    }
    Ok(g)
}
#[derive(Clone)]
struct Path {
    drv: String,
    out: String,
}
fn inspect(drv: &str) -> Result<Path> {
    ensure!(
        drv.strip_prefix("/nix/store/")
            .is_some_and(|name| name.ends_with(".drv") && !name.contains(['/', '#', '^'])),
        "expected /nix/store/*.drv"
    );
    let result = Command::new("nix")
        .args(["derivation", "show", drv])
        .output()
        .context("failed to run nix derivation show")?;
    ensure!(
        result.status.success(),
        "cannot inspect {drv}: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    let data: Value = serde_json::from_slice(&result.stdout)?;
    let drv = drv.trim_start_matches("/nix/store/").to_string();
    let out = data["derivations"][&drv]["outputs"]["out"]["path"]
        .as_str()
        .context("missing static out path")?;
    Ok(Path {
        drv,
        out: format!("/nix/store/{out}"),
    })
}

/// Check that a proposed pin is available and has a static `out`, without
/// building anything or registering new derivations.
pub fn validate_input(drv: &str) -> Result<()> {
    inspect(drv).map(|_| ())
}

fn resolve<'a>(r: &Ref, inputs: &'a BTreeMap<String, Path>, nodes: &'a [Path]) -> &'a Path {
    match r {
        Ref::Input(k) => &inputs[k],
        Ref::Node(i) => &nodes[*i],
    }
}
pub fn register(
    program: &Verified,
    paths: BTreeMap<String, String>,
) -> Result<BTreeMap<String, String>> {
    register_graph(lower(program)?, &program.program().keys, paths)
}

/// Realize one exported derivation by store path, without evaluating Nix code.
pub fn build(program: &Verified, paths: BTreeMap<String, String>, output: &str) -> Result<()> {
    let graph = lower(program)?;
    ensure!(
        graph.outputs.contains_key(output),
        "unknown output `{output}`; choose --output from: {}",
        graph.outputs.keys().cloned().collect::<Vec<_>>().join(", ")
    );
    let drvs = register_graph(graph, &program.program().keys, paths)?;
    let status = Command::new("nix")
        .args([
            "build",
            "--print-out-paths",
            &format!("{}^out", drvs[output]),
        ])
        .status()
        .context("failed to run nix build")?;
    ensure!(status.success(), "nix build failed");
    Ok(())
}

fn register_graph(
    g: Graph,
    keys: &[String],
    paths: BTreeMap<String, String>,
) -> Result<BTreeMap<String, String>> {
    let mut inputs = BTreeMap::new();
    for key in keys {
        inputs.insert(
            key.clone(),
            inspect(paths.get(key).context("missing input path")?).with_context(|| {
                format!("input `{key}`: expected {key}=/nix/store/….drv with a static out output")
            })?,
        );
    }
    let mut nodes = vec![];
    for d in g.nodes {
        let mut drvs = BTreeMap::new();
        let mut render = |parts: &ContextText| {
            let mut text = String::new();
            for p in parts {
                match p {
                    Part::Literal(s) => text += s,
                    Part::Output(r) => {
                        let path = resolve(r, &inputs, &nodes);
                        drvs.insert(
                            path.drv.clone(),
                            json!({"outputs":["out"],"dynamicOutputs":{}}),
                        );
                        text += &path.out
                    }
                }
            }
            text
        };
        let builder = render(&d.builder);
        let args = d.args.iter().map(&mut render).collect::<Vec<_>>();
        let mut env = json!({"name":d.name,"system":d.system,"builder":builder,"out":""});
        for (k, v) in &d.env {
            env[k] = json!(render(v));
        }
        let spec = json!({"version":4,"name":d.name,"system":d.system,"args":args,"builder":builder,"env":env,"inputs":{"drvs":drvs,"srcs":[]},"outputs":{"out":{}}});
        let mut cmd = Command::new("nix")
            .args(["derivation", "add"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        cmd.stdin
            .take()
            .unwrap()
            .write_all(spec.to_string().as_bytes())?;
        let res = cmd.wait_with_output()?;
        ensure!(res.status.success(), "nix derivation add failed");
        nodes.push(inspect(std::str::from_utf8(&res.stdout)?.trim())?);
    }
    Ok(g.outputs
        .iter()
        .map(|(n, r)| {
            (
                n.clone(),
                format!("/nix/store/{}", resolve(r, &inputs, &nodes).drv),
            )
        })
        .collect())
}
