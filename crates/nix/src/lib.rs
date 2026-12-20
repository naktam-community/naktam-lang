use anyhow::{Context, Result, ensure};
use naktam_eval::{ContextText, Derivation, Graph, Part, Ref};
use naktam_verify::Verified;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Write,
    process::{Command, Stdio},
};

mod emit;
mod hints;
pub use emit::emit;

fn parts(d: &Derivation) -> impl Iterator<Item = &Part> {
    std::iter::once(&d.builder)
        .chain(&d.args)
        .chain(d.env.values())
        .flatten()
}

// Canonical SRI: 32 bytes, so the final base64 digit has two zero pad bits.
fn valid_sha256(hash: &str) -> bool {
    let Some(payload) = hash.strip_prefix("sha256-") else {
        return false;
    };
    let bytes = payload.as_bytes();
    bytes.len() == 44
        && bytes[43] == b'='
        && b"AEIMQUYcgkosw048".contains(&bytes[42])
        && bytes[..42]
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || b"+/".contains(b))
}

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
        if let Some(hash) = &d.sha256 {
            ensure!(
                valid_sha256(hash),
                "{}: expected a canonical SHA-256 SRI hash",
                d.name
            );
        }
        for part in parts(d) {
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
struct Path {
    drv: String,
    out: String,
}

fn store_name(path: &str) -> Option<&str> {
    path.strip_prefix("/nix/store/").filter(|name| {
        !name.is_empty()
            && name
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"+-._?=".contains(&c))
    })
}

fn static_out(d: &Value) -> Option<String> {
    let out = &d["outputs"]["out"];
    if let Some(path) = out["path"].as_str() {
        return Some(format!("/nix/store/{path}"));
    }
    // JSON v4 encodes fixed outputs (fetchurl, fetchFromGitHub, ...) by
    // hash and method instead of path. Never accept a floating CA output.
    out["hash"].as_str()?;
    let path = d["env"]["out"].as_str()?;
    store_name(path)?;
    Some(path.into())
}

fn show<'a>(paths: impl Iterator<Item = &'a String>) -> Result<Value> {
    let result = Command::new("nix")
        .args(["derivation", "show"])
        .args(paths)
        .output()
        .context("failed to run nix derivation show")?;
    ensure!(
        result.status.success(),
        "cannot inspect derivations: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    Ok(serde_json::from_slice(&result.stdout)?)
}

// One Nix startup per batch, not per pinned source archive.
fn inspect<K: Ord + Clone + std::fmt::Display>(
    paths: &BTreeMap<K, String>,
) -> Result<BTreeMap<K, Path>> {
    if paths.is_empty() {
        return Ok(BTreeMap::new());
    }
    for (key, path) in paths {
        ensure!(
            store_name(path).is_some_and(|s| s.ends_with(".drv")),
            "input `{key}`: expected {key}=/nix/store/….drv with a static out output"
        );
    }
    let data = show(paths.values())?;
    paths
        .iter()
        .map(|(key, path)| {
            let drv = path.trim_start_matches("/nix/store/").to_owned();
            let out = static_out(&data["derivations"][&drv])
                .with_context(|| format!("input `{key}`: missing static out path for {path}"))?;
            Ok((key.clone(), Path { drv, out }))
        })
        .collect()
}

/// Validate a single pin without realizing it.
pub fn validate_input(drv: &str) -> Result<()> {
    inspect(&BTreeMap::from([("input", drv.to_owned())])).map(|_| ())
}

pub fn validate_inputs(paths: &BTreeMap<String, String>) -> Result<()> {
    inspect(paths).map(|_| ())
}

pub fn register(
    program: &Verified,
    paths: BTreeMap<String, String>,
) -> Result<BTreeMap<String, String>> {
    register_graph(lower(program)?, &program.program().keys, paths)
}

/// Realize one exported derivation by store path, without evaluating Nix code.
pub fn build(program: &Verified, paths: BTreeMap<String, String>, output: &str) -> Result<()> {
    let mut graph = lower(program)?;
    ensure!(
        graph.outputs.contains_key(output),
        "unknown output `{output}`; choose --output from: {}",
        graph.outputs.keys().cloned().collect::<Vec<_>>().join(", ")
    );
    graph.outputs.retain(|name, _| name == output);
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

#[derive(Default)]
struct Schedule<'a> {
    inputs: BTreeSet<&'a str>,
    layers: BTreeMap<usize, Vec<usize>>,
}

// Maximum distance from an export. Each dependency is strictly deeper
// than every consumer, even when that dependency is also exported.
fn schedule(g: &Graph) -> Schedule<'_> {
    let mut plan = Schedule::default();
    let mut depth = vec![None; g.nodes.len()];
    for r in g.outputs.values() {
        match r {
            Ref::Node(i) => depth[*i] = Some(0),
            Ref::Input(k) => {
                plan.inputs.insert(k);
            }
        }
    }
    for (i, d) in g.nodes.iter().enumerate().rev() {
        let Some(level) = depth[i] else { continue };
        plan.layers.entry(level).or_default().push(i);
        for part in parts(d) {
            match part {
                Part::Output(Ref::Node(n)) => depth[*n] = depth[*n].max(Some(level + 1)),
                Part::Output(Ref::Input(k)) => {
                    plan.inputs.insert(k);
                }
                Part::Literal(_) => (),
            }
        }
    }
    plan
}

fn specification(
    d: &Derivation,
    inputs: &BTreeMap<String, Path>,
    nodes: &BTreeMap<usize, Path>,
) -> Value {
    let mut drvs = BTreeMap::new();
    let mut render = |parts: &ContextText| {
        let mut text = String::new();
        for p in parts {
            match p {
                Part::Literal(s) => text += s,
                Part::Output(r) => {
                    let path = match r {
                        Ref::Input(k) => &inputs[k],
                        Ref::Node(i) => &nodes[i],
                    };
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
    let output = if let Some(hash) = &d.sha256 {
        env["outputHash"] = json!(hash);
        env["outputHashAlgo"] = json!("sha256");
        env["outputHashMode"] = json!("flat");
        json!({"method":"flat", "hash":hash})
    } else {
        json!({})
    };
    json!({"version":4,"name":d.name,"system":d.system,"args":args,"builder":builder,"env":env,"inputs":{"drvs":drvs,"srcs":[]},"outputs":{"out":output}})
}

fn add_node(spec: &Value) -> Result<String> {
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
    let drv = std::str::from_utf8(&res.stdout)?.trim().to_owned();
    ensure!(
        store_name(&drv).is_some_and(|s| s.ends_with(".drv")),
        "invalid result from nix derivation add"
    );
    Ok(drv)
}

fn register_graph(
    g: Graph,
    keys: &[String],
    paths: BTreeMap<String, String>,
) -> Result<BTreeMap<String, String>> {
    ensure!(
        keys.iter().all(|k| paths.contains_key(k)),
        "missing input path"
    );
    // Keep the checked input names, but unrelated pins need not be in the
    // local store (e.g. CMake when building only ed).
    let plan = schedule(&g);
    let mut paths = paths;
    paths.retain(|key, _| plan.inputs.contains(key.as_str()));
    let inputs = inspect(&paths)?;
    let mut nodes = BTreeMap::new();
    let mut registered = BTreeMap::new();
    let index = hints::Index::open(&g, &plan);
    for (depth, ids) in plan.layers.into_iter().rev() {
        // Nix accepts one derivation per add. Bound concurrent processes
        // and inspect intermediate paths once per dependency layer.
        let mut batch = BTreeMap::new();
        let mut pending = Vec::new();
        for i in ids {
            let spec = specification(&g.nodes[i], &inputs, &nodes);
            if let Some(path) = index.as_ref().and_then(|idx| idx.lookup(i, &spec)) {
                registered.insert(i, format!("/nix/store/{}", path.drv));
                nodes.insert(i, path);
            } else {
                pending.push((i, spec));
            }
        }
        for chunk in pending.chunks(4) {
            std::thread::scope(|scope| -> Result<()> {
                let jobs: Vec<_> = chunk
                    .iter()
                    .map(|(i, spec)| (*i, scope.spawn(move || add_node(spec))))
                    .collect();
                for (i, job) in jobs {
                    batch.insert(i, job.join().unwrap()?);
                }
                Ok(())
            })?;
        }
        if depth > 0 {
            nodes.extend(inspect(&batch)?);
        }
        registered.extend(batch);
    }
    if let Some(index) = index {
        index.save(&registered);
    }
    Ok(g.outputs
        .into_iter()
        .map(|(name, r)| {
            let drv = match r {
                Ref::Input(k) => paths[&k].clone(),
                Ref::Node(i) => registered[&i].clone(),
            };
            (name, drv)
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_static_outputs_can_be_pinned() {
        let path = "/nix/store/wj7phsmi7ncidl8k00p489krqss7n9sd-hello-2.12.3.tar.gz";
        let mut d =
            json!({"outputs":{"out":{"method":"flat","hash":"sha256-test"}},"env":{"out":path}});
        assert_eq!(static_out(&d).as_deref(), Some(path));
        d["env"]["out"] = json!("/tmp/source");
        assert_eq!(static_out(&d), None);
        d["env"]["out"] = json!(path);
        d["outputs"]["out"] = json!({"method":"nar","hashAlgo":"sha256"});
        assert_eq!(static_out(&d), None);
        d["outputs"]["out"] = json!({"path":path.strip_prefix("/nix/store/").unwrap()});
        assert_eq!(static_out(&d).as_deref(), Some(path));
    }

    #[test]
    fn registration_takes_the_longest_path_and_skips_unused_nodes() {
        let node = |refs: &[usize]| Derivation {
            sha256: None,
            name: "test".into(),
            system: "x".into(),
            builder: vec![],
            args: vec![],
            env: BTreeMap::from([(
                "deps".into(),
                refs.iter().map(|&i| Part::Output(Ref::Node(i))).collect(),
            )]),
        };
        let mut g = Graph {
            nodes: vec![
                node(&[]),
                node(&[0]),
                node(&[0]),
                node(&[0, 1, 2]),
                node(&[3]),
            ],
            outputs: BTreeMap::from([("lib".into(), Ref::Node(0)), ("app".into(), Ref::Node(3))]),
        };
        g.nodes[2]
            .builder
            .push(Part::Output(Ref::Input("cmake".into())));
        assert_eq!(schedule(&g).inputs, BTreeSet::from(["cmake"]));
        assert_eq!(
            schedule(&g).layers,
            BTreeMap::from([(0, vec![3]), (1, vec![2, 1]), (2, vec![0])])
        );
        g.outputs.remove("app");
        assert!(schedule(&g).inputs.is_empty());
        assert_eq!(schedule(&g).layers, BTreeMap::from([(0, vec![0])]));
        g.outputs
            .insert("lib".into(), Ref::Input("external".into()));
        assert!(schedule(&g).layers.is_empty());
        assert_eq!(schedule(&g).inputs, BTreeSet::from(["external"]));
    }
}
