//! A local index of candidate store paths, never a source of derivation data.
//! Reconstruct every spec from the checked graph and compare it against Nix's
//! own record, including dependency edges. A miss only costs a normal add.
use super::{Graph, Path, Schedule, show, static_out, store_name};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    env, fs,
    hash::{DefaultHasher, Hash, Hasher},
    path::PathBuf,
};

pub struct Index {
    file: PathBuf,
    candidates: BTreeMap<usize, String>,
    records: Value,
}

impl Index {
    pub fn open(graph: &Graph, plan: &Schedule<'_>) -> Option<Self> {
        if plan.layers.is_empty() {
            return None;
        }
        let base = env::var_os("XDG_CACHE_HOME")
            .map(PathBuf::from)
            .or_else(|| env::var_os("HOME").map(|p| PathBuf::from(p).join(".cache")))?;
        if !base.is_absolute() {
            return None;
        }
        // Key by the selected names, not the source or flags. Edits can
        // reuse unaffected nodes, and a collision is just another miss.
        let mut key = DefaultHasher::new();
        let mut ids = plan.layers.values().flatten().copied().collect::<Vec<_>>();
        ids.sort_unstable();
        for &id in &ids {
            graph.nodes[id].name.hash(&mut key);
        }
        let file = base
            .join("naktam")
            .join(format!("{:016x}.json", key.finish()));
        let mut index = Self {
            file,
            candidates: BTreeMap::new(),
            records: Value::Null,
        };
        index.load(graph, &ids);
        Some(index)
    }

    fn load(&mut self, graph: &Graph, ids: &[usize]) -> Option<()> {
        // One store path and numeric ID per node. Ignore oversized files,
        // pipes and links rather than reading arbitrary data as an index.
        let meta = self.file.symlink_metadata().ok()?;
        if !meta.is_file() || meta.len() > (ids.len() as u64) * 320 {
            return None;
        }
        let paths: BTreeMap<usize, String> =
            serde_json::from_slice(&fs::read(&self.file).ok()?).ok()?;
        if !paths.keys().copied().eq(ids.iter().copied()) {
            return None;
        }
        for (&id, path) in &paths {
            let (hash, name) = store_name(path)?.split_once('-')?;
            if hash.len() != 32
                || !hash
                    .bytes()
                    .all(|c| b"0123456789abcdfghijklmnpqrsvwxyz".contains(&c))
                || name.strip_suffix(".drv")? != graph.nodes[id].name
            {
                return None;
            }
        }
        self.records = show(paths.values()).ok()?;
        self.candidates = paths;
        Some(())
    }

    pub fn lookup(&self, id: usize, spec: &Value) -> Option<Path> {
        let drv = store_name(self.candidates.get(&id)?)?;
        let actual = &self.records["derivations"][drv];
        let out = static_out(actual)?;
        // The only fields added by Nix are the output paths. Fixed-output
        // derivations retain their original method and hash in outputs.out.
        let mut expected = spec.clone();
        expected["env"]["out"] = json!(out);
        if expected["outputs"]["out"] == json!({}) {
            expected["outputs"]["out"] = json!({"path":store_name(&out)?});
        }
        (expected == *actual).then(|| Path {
            drv: drv.into(),
            out,
        })
    }

    pub fn save(&self, paths: &BTreeMap<usize, String>) -> Option<()> {
        if *paths == self.candidates {
            return Some(());
        }
        let dir = self.file.parent()?;
        fs::create_dir_all(dir).ok()?;
        let mut tmp = tempfile::NamedTempFile::new_in(dir).ok()?;
        serde_json::to_writer(&mut tmp, paths).ok()?;
        tmp.persist(&self.file).ok()?;
        Some(())
    }
}
