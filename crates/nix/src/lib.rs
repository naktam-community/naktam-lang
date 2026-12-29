use anyhow::{Context, Result, ensure};
use naktam_core::objects::{Object, Objects, StoreInput, output_name, store_name};
use naktam_eval::{ContextText, Derivation, Export, Graph, Part, Ref};
use naktam_verify::Verified;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Write,
    process::{Command, Stdio},
};

mod derived;
mod emit;
pub mod export;
mod hints;
mod inspect;
mod native;
pub mod review;
pub use emit::emit;
pub use inspect::inspect;

fn parts(d: &Derivation) -> impl Iterator<Item = &Part> {
    std::iter::once(&d.builder)
        .chain(&d.args)
        .chain(d.env.values())
        .flatten()
}

use naktam_core::objects::{derivation_name, derivation_output, valid_sha256};

pub fn lower(program: &Verified) -> Result<Graph> {
    let mut graph = validate(program, naktam_eval::graph(program)?)?;
    graph.independent = schedule(&graph)
        .layers
        .into_values()
        .rev()
        .filter(|group| group.len() > 1)
        .collect();
    Ok(graph)
}

// Both exports and contextual values carry the same dependency edges.
#[derive(Clone, Copy)]
enum Edge<'a> {
    Source(&'a str),
    Deferred(&'a str, &'a str),
    Producer(&'a Ref, Option<&'a str>),
}
impl<'a> From<&'a Export> for Edge<'a> {
    fn from(export: &'a Export) -> Self {
        match export {
            Export::Store(k) => Self::Source(k),
            Export::Drv(r) => Self::Producer(r, None),
            Export::Selected { drv, name } => Self::Producer(drv, Some(name)),
        }
    }
}
fn edge(part: &Part) -> Option<Edge<'_>> {
    match part {
        Part::Store(k) => Some(Edge::Source(k)),
        Part::Deferred { input, name } => Some(Edge::Deferred(input, name)),
        Part::Producer(r) => Some(Edge::Producer(r, None)),
        Part::Output(r) => Some(Edge::Producer(r, Some("out"))),
        Part::Named { drv, name } => Some(Edge::Producer(drv, Some(name))),
        Part::Literal(_) => None,
    }
}
fn validate(program: &Verified, g: Graph) -> Result<Graph> {
    let check = |edge: Edge, limit: usize| -> Result<()> {
        match edge {
            Edge::Deferred(k, name) => ensure!(
                matches!(program.stores().get(k), Some(StoreInput::Selected(n)) if n == name)
                    && output_name(name),
                "invalid deferred selection for `{k}`"
            ),
            Edge::Source(k) => ensure!(
                program.stores().get(k) == Some(&StoreInput::Direct),
                "unknown store input `{k}`"
            ),
            Edge::Producer(r, name) => {
                if let Some(name) = name {
                    ensure!(output_name(name), "invalid output name {name:?}");
                }
                match r {
                    Ref::Node(i) => {
                        ensure!(*i < limit, "not in dependency order");
                        if let Some(name) = name {
                            let d = &g.nodes[*i];
                            ensure!(
                                d.outputs.iter().any(|o| o == name),
                                "{}: missing output `{name}`; available: {}",
                                d.name,
                                d.outputs.join(", ")
                            );
                        }
                    }
                    Ref::Input(k) => {
                        ensure!(program.input_keys().contains(k), "unknown input {k}");
                        if let Some(selection) = program.stores().get(k) {
                            ensure!(
                                matches!(selection,StoreInput::Selected(output) if Some(output.as_str())==name),
                                "invalid producer selection for `{k}`"
                            );
                        }
                    }
                }
            }
        }
        Ok(())
    };
    if let Some(frontier) = &g.deferred {
        for dep in frontier.inputs() {
            check(dep.into(), g.nodes.len())?;
        }
    }
    for export in g.outputs.values() {
        check(export.into(), g.nodes.len())?;
    }
    for (i, d) in g.nodes.iter().chain(&g.generator).enumerate() {
        ensure!(
            derivation_name(&d.name),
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
                d.outputs == ["out"],
                "{}: fixed outputs require a single out",
                d.name
            );
            ensure!(
                valid_sha256(hash),
                "{}: expected a canonical SHA-256 SRI hash",
                d.name
            );
        }
        ensure!(!d.outputs.is_empty(), "{}: empty outputs list", d.name);
        let mut seen = BTreeSet::new();
        for name in &d.outputs {
            ensure!(
                derivation_output(name),
                "{}: invalid output name {name:?}",
                d.name
            );
            ensure!(seen.insert(name), "{}: duplicate output `{name}`", d.name);
            ensure!(
                !d.env.contains_key(name),
                "{}: environment shadows output `{name}`",
                d.name
            );
        }
        for part in parts(d) {
            if let Part::Literal(s) = part {
                ensure!(!s.contains('\0'), "NUL in argument");
            }
            if let Some(dep) = edge(part) {
                check(dep, i)?;
            }
        }
    }
    Ok(g)
}
// Never pass a relative path, flake reference or arbitrary installable to Nix.
fn concrete_name(path: &str) -> Option<&str> {
    let base = store_name(path)?;
    let (hash, name) = base.split_once('-')?;
    (hash.len() == 32
        && !name.is_empty()
        && hash
            .bytes()
            .all(|c| b"0123456789abcdfghijklmnpqrsvwxyz".contains(&c)))
    .then_some(base)
}
struct Path {
    drv: String,
    outputs: BTreeMap<String, String>,
}
impl Path {
    fn read(drv: &str, d: &Value) -> Result<Self> {
        let mut outputs = BTreeMap::new();
        for name in d["outputs"]
            .as_object()
            .with_context(|| format!("missing derivation {drv}"))?
            .keys()
        {
            ensure!(output_name(name), "invalid output name in {drv}");
            let path = if let Some(path) = static_output(d, name) {
                path
            } else {
                let output = &d["outputs"][name];
                ensure!(
                    output.is_object()
                        && output.get("path").is_none()
                        && output.get("hash").is_none(),
                    "{drv}^{name}: invalid static output path"
                );
                derived::placeholder(drv, name)
            };
            outputs.insert(name.clone(), path);
        }
        ensure!(!outputs.is_empty(), "no outputs in {drv}");
        Ok(Self {
            drv: drv.to_owned(),
            outputs,
        })
    }
    fn get(&self, name: &str) -> Result<&str> {
        self.outputs.get(name).map(String::as_str).with_context(|| {
            format!(
                "{}: missing output `{name}`; available: {}",
                self.drv,
                self.outputs.keys().cloned().collect::<Vec<_>>().join(", ")
            )
        })
    }
}

fn static_output(d: &Value, name: &str) -> Option<String> {
    let out = &d["outputs"][name];
    if let Some(path) = out["path"].as_str() {
        let full = format!("/nix/store/{path}");
        concrete_name(&full)?;
        return Some(full);
    }
    // JSON v4 encodes fixed outputs (fetchurl, fetchFromGitHub, ...) by
    // hash and method instead of path. Floating outputs need placeholders.
    out["hash"].as_str()?;
    let path = d["env"][name].as_str()?;
    concrete_name(path)?;
    Some(path.into())
}

fn show<'a>(paths: impl Iterator<Item = &'a String>, offline: bool) -> Result<Value> {
    let result = Command::new("nix")
        .args(["derivation", "show"])
        .args(offline.then_some("--offline"))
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
fn inspect_drvs<K: Ord + Clone + std::fmt::Display>(
    paths: &BTreeMap<K, String>,
    offline: bool,
) -> Result<BTreeMap<K, Path>> {
    if paths.is_empty() {
        return Ok(BTreeMap::new());
    }
    for (key, path) in paths {
        ensure!(
            concrete_name(path).is_some_and(|s| s.ends_with(".drv")),
            "input `{key}`: expected {key}=/nix/store/….drv with valid output selectors"
        );
    }
    let data = show(paths.values(), offline)?;
    paths
        .iter()
        .map(|(key, path)| {
            let drv = path.trim_start_matches("/nix/store/").to_owned();
            let path = Path::read(&drv, &data["derivations"][&drv])
                .with_context(|| format!("input `{key}`"))?;
            Ok((key.clone(), path))
        })
        .collect()
}

fn input_root<'a>(key: &str, obj: &'a Object) -> Result<&'a str> {
    let root = match obj {
        Object::Drv(drv) | Object::Output { drv, .. } => {
            let root = naktam_core::objects::deriving_path(drv)
                .with_context(|| format!("expected {key}=/nix/store/….drv"))?;
            ensure!(
                root == drv || matches!(obj, Object::Output { .. }),
                "a recursive path needs a final output selection"
            );
            root
        }
        Object::Store(path) => path,
    };
    ensure!(
        concrete_name(root).is_some(),
        "input `{key}`: expected a concrete /nix/store/ path, got `{root}`"
    );
    Ok(root)
}

/// Query validity, not substitutability. Never realize an output or interpret
/// an unvalidated string as an installable. Aliases share one root lookup.
pub fn missing_inputs(objects: &Objects) -> Result<BTreeSet<String>> {
    let mut roots = BTreeMap::<_, Vec<_>>::new();
    for (key, obj) in objects {
        roots.entry(input_root(key, obj)?).or_default().push(key);
    }
    let mut missing = BTreeSet::new();
    if !roots.is_empty() {
        let result = Command::new("nix-store")
            .args(["--check-validity", "--print-invalid"])
            .args(roots.keys())
            .output()
            .context("failed to run nix-store --check-validity")?;
        ensure!(
            result.status.success(),
            "cannot check store validity: {}",
            String::from_utf8_lossy(&result.stderr)
        );
        for path in std::str::from_utf8(&result.stdout)?.lines() {
            let keys = roots
                .get(path)
                .with_context(|| format!("unexpected store path `{path}`"))?;
            missing.extend(keys.iter().copied().cloned());
        }
    }
    Ok(missing)
}

fn inspect_inputs(objects: &Objects, offline: bool) -> Result<BTreeMap<String, Path>> {
    let mut drvs = BTreeMap::new();
    let mut sources = BTreeSet::new();
    for (key, obj) in objects {
        let root = input_root(key, obj)?;
        if matches!(obj, Object::Store(_)) {
            sources.insert(root);
        } else {
            drvs.insert(key.clone(), root.to_string());
        }
    }
    if !sources.is_empty() {
        let check = Command::new("nix")
            .arg("path-info")
            .args(offline.then_some("--offline"))
            .args(sources)
            .output()
            .context("failed to run nix path-info")?;
        ensure!(
            check.status.success(),
            "cannot access store inputs; provision missing objects: {}",
            String::from_utf8_lossy(&check.stderr)
        );
    }
    let mut paths = inspect_drvs(&drvs, offline)?;
    for (key, obj) in objects {
        if let Object::Output { drv, name } = obj {
            ensure!(output_name(name), "invalid output selector");
            let path = paths.get_mut(key).unwrap();
            let first = drv.split('^').nth(1).unwrap_or(name);
            path.get(first).with_context(|| format!("input `{key}`"))?;
            if drv.contains('^') {
                path.drv = drv.strip_prefix("/nix/store/").unwrap().into();
                path.outputs =
                    BTreeMap::from([(name.clone(), derived::placeholder(&path.drv, name))]);
            }
        }
    }
    Ok(paths)
}

pub fn validate_inputs(objects: &Objects) -> Result<()> {
    inspect_inputs(objects, false).map(|_| ())
}

pub fn validate_local_inputs(objects: &Objects) -> Result<()> {
    inspect_inputs(objects, true).map(|_| ())
}

pub fn register(program: &Verified, paths: Objects) -> Result<Objects> {
    register_graph(lower(program)?, program, paths, false, None)
}

pub fn register_selected(program: &Verified, paths: Objects, output: &str) -> Result<Objects> {
    let graph = validate(program, naktam_eval::selected_graph(program, output)?)?;
    register_graph(graph, program, paths, false, Some(output))
}

pub fn build_target(program: &Verified, paths: Objects, output: &str) -> Result<String> {
    let graph = validate(program, naktam_eval::selected_graph(program, output)?)?;
    let objects = register_graph(graph, program, paths, true, Some(output))?;
    Ok(match &objects[output] {
        Object::Drv(drv) => format!("{drv}^out"),
        Object::Output { drv, name } => format!("{drv}^{name}"),
        Object::Store(path) => path.clone(),
    })
}

pub fn build(program: &Verified, paths: Objects, output: &str) -> Result<()> {
    let target = build_target(program, paths, output)?;
    let status = Command::new("nix")
        .args(["build", "--print-out-paths", &target])
        .status()
        .context("failed to run nix build")?;
    ensure!(status.success(), "nix build failed for {target}");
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
    fn visit<'a>(
        edge: Edge<'a>,
        level: usize,
        plan: &mut Schedule<'a>,
        depth: &mut [Option<usize>],
    ) {
        match edge {
            Edge::Producer(Ref::Node(i), _) => depth[*i] = depth[*i].max(Some(level)),
            Edge::Source(k) | Edge::Deferred(k, _) => {
                plan.inputs.insert(k);
            }
            Edge::Producer(Ref::Input(k), _) => {
                plan.inputs.insert(k);
            }
        }
    }
    for r in g.outputs.values() {
        visit(r.into(), 0, &mut plan, &mut depth);
    }
    for (i, d) in g.nodes.iter().enumerate().rev() {
        let Some(level) = depth[i] else { continue };
        plan.layers.entry(level).or_default().push(i);
        for dep in parts(d).filter_map(edge) {
            visit(dep, level + 1, &mut plan, &mut depth);
        }
    }
    plan
}

#[cfg(unix)]
fn register_image(image: &[u8]) -> Result<String> {
    use std::os::unix::fs::PermissionsExt;
    let mut file = tempfile::NamedTempFile::new()?;
    file.write_all(image)?;
    file.as_file()
        .set_permissions(std::fs::Permissions::from_mode(0o755))?;
    let result = Command::new("nix")
        .args(["store", "add", "--name", "naktam-builder"])
        .arg(file.path())
        .output()?;
    ensure!(
        result.status.success(),
        "cannot register native builder: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    let path = String::from_utf8(result.stdout)?.trim().to_owned();
    ensure!(
        concrete_name(&path).is_some(),
        "invalid native builder path"
    );
    Ok(path)
}

#[cfg(not(unix))]
fn register_image(_: &[u8]) -> Result<String> {
    anyhow::bail!("native registration requires Unix")
}

fn specification(
    d: &Derivation,
    inputs: &BTreeMap<String, Path>,
    nodes: &BTreeMap<usize, Path>,
    objects: &Objects,
) -> Result<Value> {
    let mut requirements: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    let mut srcs = BTreeSet::<String>::new();
    let mut render = |parts: &ContextText| -> Result<String> {
        let mut text = String::new();
        for p in parts {
            match p {
                Part::Literal(s) => text += s,
                Part::Store(k) => {
                    let Object::Store(path) = &objects[k] else {
                        anyhow::bail!("expected store input `{k}`")
                    };
                    srcs.insert(store_name(path).context("invalid source path")?.into());
                    text += path;
                }
                Part::Deferred { input, .. } => {
                    // For a recursive selection only its root is a store path.
                    // The full chain stays in the capture metadata below.
                    let root = inputs[input].drv.split('^').next().unwrap();
                    text += "/nix/store/";
                    text += root;
                    srcs.insert(root.to_owned());
                }
                Part::Producer(r) => {
                    let path = match r {
                        Ref::Input(k) => &inputs[k],
                        Ref::Node(i) => &nodes[i],
                    };
                    text += "/nix/store/";
                    text += &path.drv;
                    srcs.insert(path.drv.clone());
                }
                Part::Output(r) | Part::Named { drv: r, .. } => {
                    let name = match p {
                        Part::Named { name, .. } => name.as_str(),
                        _ => "out",
                    };
                    let path = match r {
                        Ref::Input(k) => &inputs[k],
                        Ref::Node(i) => &nodes[i],
                    };
                    requirements
                        .entry(&path.drv)
                        .or_default()
                        .insert(name.to_owned());
                    text += path.get(name)?;
                }
            }
        }
        Ok(text)
    };
    let mut builder = render(&d.builder)?;
    let args = d.args.iter().map(&mut render).collect::<Result<Vec<_>>>()?;
    let mut env = json!({"name":d.name,"system":d.system});
    for (k, v) in &d.env {
        env[k] = json!(render(v)?);
    }
    let writer = d
        .published
        .as_ref()
        .map(|program| program.builder())
        .transpose()?;
    if let Some(image) = d.image.as_ref().or(writer.as_ref()) {
        builder = register_image(image)?;
        srcs.insert(
            store_name(&builder)
                .context("invalid native builder path")?
                .into(),
        );
    }
    let generator = d.native.as_ref().is_some_and(|n| n.generator);
    let name = if generator {
        format!("{}.drv", d.name)
    } else {
        d.name.clone()
    };
    env["name"] = json!(name);
    if let Some(native) = &d.native {
        builder = register_image(&native.image()?)?;
        srcs.insert(store_name(&builder).unwrap().into());
        if generator {
            for (i, image) in native.worker_images().enumerate() {
                let worker = register_image(&image?)?;
                srcs.insert(store_name(&worker).unwrap().into());
                env[format!("naktamWorker{i}")] = json!(worker);
            }
            let client = native::client()?;
            let writer = register_image(naktam_eval::Native::payload_writer())?;
            srcs.insert(store_name(&writer).unwrap().into());
            env["naktamWriter"] = json!(writer);
            srcs.insert(
                store_name(client.strip_suffix("/bin/nix").unwrap())
                    .unwrap()
                    .into(),
            );
            env["requiredSystemFeatures"] = json!("builder-rpc-v0");
            env["naktamClient"] = json!(client);
        }
        for (i, r) in native.captures.iter().enumerate() {
            if let Edge::Producer(r, selected) = r.into() {
                let producer = match r {
                    Ref::Node(j) => &nodes[j],
                    Ref::Input(k) => &inputs[k],
                };
                let mut info = format!("/nix/store/{} {}", producer.drv, selected.unwrap_or(""));
                if let [Part::Deferred { name, .. }] = d.args[i].as_slice() {
                    info += &format!(" {name} {}", producer.get(name)?);
                    env[format!("naktamDeferred{i}")] = json!(name);
                } else if selected.is_none() {
                    for (k, v) in &producer.outputs {
                        info += &format!(" {k} {v}");
                    }
                }
                env[format!("naktamRef{i}")] = json!(info);
            }
        }
    }
    env["builder"] = json!(builder);
    for name in &d.outputs {
        env[name] = json!("");
    }
    if d.outputs != ["out"] {
        env["outputs"] = json!(d.outputs.join(" "));
    }
    let drvs = derived::dependencies(requirements);
    let output = if generator {
        env.as_object_mut().unwrap().remove("out");
        json!({"method":"text","hashAlgo":"sha256"})
    } else if let Some(hash) = &d.sha256 {
        env["outputHash"] = json!(hash);
        env["outputHashAlgo"] = json!("sha256");
        env["outputHashMode"] = json!("flat");
        json!({"method":"flat", "hash":hash})
    } else {
        json!({})
    };
    let outputs: BTreeMap<_, _> = d.outputs.iter().map(|name| (name, &output)).collect();
    Ok(
        json!({"version":4,"name":name,"system":d.system,"args":args,"builder":builder,"env":env,"inputs":{"drvs":drvs,"srcs":srcs},"outputs":outputs}),
    )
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
        concrete_name(&drv).is_some_and(|s| s.ends_with(".drv")),
        "invalid result from nix derivation add"
    );
    Ok(drv)
}

fn register_graph(
    mut g: Graph,
    program: &Verified,
    paths: Objects,
    realize: bool,
    selection: Option<&str>,
) -> Result<Objects> {
    let dynamic = g.generator.is_some();
    if let Some(mut generator) = g.generator.take() {
        if let Some(key) = selection {
            ensure!(
                naktam_core::objects::valid_key(key),
                "invalid dynamic export key"
            );
        }
        generator.env.insert(
            "naktamSelect".into(),
            vec![Part::Literal(selection.unwrap_or("").into())],
        );
        g.outputs.insert(
            selection.unwrap_or("manifest").into(),
            Export::Drv(Ref::Node(g.nodes.len())),
        );
        g.nodes.push(generator);
    }
    for key in program.input_keys() {
        let obj = paths.get(key).with_context(|| {
            format!(
                "{}missing input path for `{key}`",
                if dynamic { "deferred Build: " } else { "" }
            )
        })?;
        ensure!(
            program.stores().get(key) == obj.store_input().as_ref(),
            "input `{key}` does not match checked kind"
        );
    }
    let generates = |id: usize| g.nodes[id].native.as_ref().is_some_and(|n| n.generator);
    if (0..g.nodes.len()).any(generates) {
        native::client()?;
    }
    // Keep the checked input names, but unrelated pins need not be in the
    // local store (e.g. CMake when building only ed).
    let plan = schedule(&g);
    let mut paths = paths;
    paths.retain(|key, _| plan.inputs.contains(key.as_str()));
    let inputs = inspect_inputs(&paths, false)?;
    for (key, export) in &g.outputs {
        if let Edge::Producer(r, selected) = export.into()
            && let Some(name) = selected.or(realize.then_some("out"))
        {
            match r {
                Ref::Input(k) => {
                    inputs[k]
                        .get(name)
                        .with_context(|| format!("export `{key}` from `{k}`"))?;
                }
                Ref::Node(i) => ensure!(
                    g.nodes[*i].outputs.iter().any(|o| o == name),
                    "export `{key}`: missing output `{name}`; select a named output explicitly"
                ),
            }
        }
    }
    let mut nodes = BTreeMap::new();
    let mut registered = BTreeMap::new();
    let index = hints::Index::open(&g, &plan);
    for (depth, ids) in plan.layers.into_iter().rev() {
        // Nix accepts one derivation per add. Bound concurrent processes
        // and inspect intermediate paths once per dependency layer.
        let mut batch = BTreeMap::new();
        let mut pending = Vec::new();
        for i in ids {
            let spec = specification(&g.nodes[i], &inputs, &nodes, &paths)
                .with_context(|| format!("constructing {}", g.nodes[i].name))?;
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
            for (id, mut producer) in inspect_drvs(&batch, false)? {
                if generates(id) {
                    producer.drv.push_str("^out");
                    producer.outputs = BTreeMap::from([(
                        "out".into(),
                        derived::placeholder(&producer.drv, "out"),
                    )]);
                }
                nodes.insert(id, producer);
            }
        }
        registered.extend(batch);
    }
    if let Some(index) = index {
        index.save(&registered);
    }
    Ok(g.outputs
        .into_iter()
        .map(|(name, r)| {
            let producer = |r: Ref| match r {
                Ref::Input(k) => format!("/nix/store/{}", inputs[&k].drv),
                Ref::Node(i) if generates(i) => format!("{}^out", registered[&i]),
                Ref::Node(i) => registered[&i].clone(),
            };
            let object = match r {
                Export::Drv(d) if dynamic => Object::Output {
                    drv: producer(d),
                    name: "out".into(),
                },
                Export::Drv(d) => Object::Drv(producer(d)),
                Export::Store(k) => paths[&k].clone(),
                Export::Selected { drv, name } => Object::Output {
                    drv: producer(drv),
                    name,
                },
            };
            (name, object)
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn floating_outputs_require_downstream_placeholders() {
        let path = "/nix/store/wj7phsmi7ncidl8k00p489krqss7n9sd-hello-2.12.3.tar.gz";
        let mut d =
            json!({"outputs":{"out":{"method":"flat","hash":"sha256-test"}},"env":{"out":path}});
        assert_eq!(static_output(&d, "out").as_deref(), Some(path));
        d["env"]["out"] = json!("/tmp/source");
        assert_eq!(static_output(&d, "out"), None);
        d["env"]["out"] = json!(path);
        d["outputs"]["out"] = json!({"method":"nar","hashAlgo":"sha256"});
        assert_eq!(static_output(&d, "out"), None);
        d["outputs"]["out"] = json!({"path":path.strip_prefix("/nix/store/").unwrap()});
        assert_eq!(static_output(&d, "out").as_deref(), Some(path));
    }

    #[test]
    fn registration_takes_the_longest_path_and_skips_unused_nodes() {
        let node = |refs: &[usize]| Derivation {
            workspace: None,
            published: None,
            native: None,
            image: None,
            persistence: None,
            sha256: None,
            outputs: vec!["out".into()],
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
            bindings: BTreeMap::new(),
            independent: vec![],
            generator: None,
            deferred: None,
            inputs: BTreeMap::new(),
            nodes: vec![
                node(&[]),
                node(&[0]),
                node(&[0]),
                node(&[0, 1, 2]),
                node(&[3]),
            ],
            outputs: BTreeMap::from([
                ("lib".into(), Export::Drv(Ref::Node(0))),
                ("app".into(), Export::Drv(Ref::Node(3))),
            ]),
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
            .insert("lib".into(), Export::Drv(Ref::Input("external".into())));
        assert!(schedule(&g).layers.is_empty());
        assert_eq!(schedule(&g).inputs, BTreeSet::from(["external"]));
    }
}
