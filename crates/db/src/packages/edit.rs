//! Edit the declaring package only. Resolve the prospective graph in memory
//! so a bad dependency never becomes visible to the compiler or editor.
use super::{
    Diff, Fetch, Graph, LOCK_FILE, Libraries, LockFile, MANIFEST_FILE, Resolver, git_revision,
    locked_graph, parse_manifest, stage_lock,
};
use anyhow::{Context, Result, ensure};
use std::{
    collections::BTreeMap,
    fs,
    io::Write,
    path::{Path, PathBuf},
};
use tempfile::NamedTempFile;
use toml_edit::{DocumentMut, ImDocument, InlineTable, Item, Table, value};

pub enum Change<'a> {
    AddPath(&'a Path),
    AddGit { url: &'a str, rev: &'a str },
    Remove,
}

// Serialize package writers, not readers. Lock the directory rather than a
// file whose inode we are about to replace. No persistent sentinel needed.
#[cfg(unix)]
pub(super) fn writer(root: &Path) -> Result<fs::File> {
    let dir = fs::File::open(root)?;
    dir.try_lock()
        .context("cannot acquire package write lock")?;
    Ok(dir)
}

// CLI paths are relative to the caller, manifest paths to the package root.
fn relative(root: &Path, path: &Path) -> Result<String> {
    let path = path
        .canonicalize()
        .with_context(|| format!("cannot resolve dependency {}", path.display()))?;
    ensure!(path != root, "a package cannot depend on itself");
    let base = root
        .ancestors()
        .find(|p| path.starts_with(p))
        .context("dependency must be on the same filesystem root")?;
    let mut relative = std::path::PathBuf::new();
    for _ in root.strip_prefix(base)?.components() {
        relative.push("..");
    }
    relative.push(path.strip_prefix(base)?);
    Ok(relative
        .to_str()
        .context("dependency path must be UTF-8")?
        .replace(std::path::MAIN_SEPARATOR, "/"))
}

fn rewrite(root: &Path, original: &str, alias: &str, change: Change<'_>) -> Result<String> {
    let mut doc = original.parse::<DocumentMut>()?;
    let deps = doc
        .entry("dependencies")
        .or_insert_with(|| Item::Table(Table::new()))
        .as_table_like_mut()
        .context("expected a dependencies table")?;
    if !matches!(change, Change::Remove) {
        ensure!(
            !deps.contains_key(alias),
            "dependency `{alias}` already exists"
        );
    }
    match change {
        Change::Remove => ensure!(
            deps.remove(alias).is_some(),
            "no direct dependency `{alias}`"
        ),
        Change::AddPath(path) => {
            let mut spec = InlineTable::new();
            spec.insert("path", relative(root, path)?.into());
            deps.insert(alias, value(spec));
        }
        Change::AddGit { url, rev } => {
            let mut spec = InlineTable::new();
            spec.insert("git", url.into());
            spec.insert("rev", rev.into());
            deps.insert(alias, value(spec));
        }
    }
    let mut text = doc.to_string();
    if !original.ends_with('\n') && text.ends_with('\n') {
        text.pop();
    }
    if original.contains("\r\n") {
        text = text.replace('\n', "\r\n");
    }
    Ok(text)
}

/// Like `resolve`, refresh the entire source lock, not artifact pins. The
/// removed edge need not be available. A fetched checkout may remain cached
/// after rejection, but neither tracked file is written until validation.
pub fn edit(dir: &Path, alias: &str, change: Change<'_>, fetch: Fetch) -> Result<()> {
    Libraries::validate_name(alias)?;
    let editor = Editor::open(dir)?;
    let text = rewrite(&editor.root, &editor.original, alias, change)?;
    let (lock, _) = editor.resolve(&text, fetch, None)?;
    editor.publish(&text, &lock)
}

/// The diff and import scopes come from the same resolution. Keep the writer
/// guard through verification; dropping the candidate publishes nothing.
pub struct Pin {
    pub diff: Diff,
    pub libraries: Libraries,
    editor: Editor,
    replacement: Option<(String, LockFile)>,
}

impl Pin {
    pub fn apply(self) -> Result<Diff> {
        if let Some((text, lock)) = self.replacement {
            self.editor.publish(&text, &lock)?;
        }
        Ok(self.diff)
    }
}

// Validate every edge before fetching anything. Splice only the selected TOML
// values: identical revisions may also occur on unrelated edges or in comments.
fn pin_text(original: &str, pins: &BTreeMap<String, String>) -> Result<Option<String>> {
    ensure!(!pins.is_empty(), "expected at least one Git pin");
    let doc = ImDocument::parse(original)?;
    let mut edits = Vec::new();
    for (alias, rev) in pins {
        Libraries::validate_name(alias)?;
        ensure!(
            git_revision(rev),
            "package `{alias}` needs a full lowercase Git commit ID"
        );
        let dep = doc
            .get("dependencies")
            .and_then(|deps| deps.get(alias.as_str()))
            .with_context(|| format!("no direct dependency `{alias}`"))?;
        let pin = dep
            .get("rev")
            .filter(|_| dep.get("git").is_some())
            .with_context(|| format!("dependency `{alias}` is not a Git pin"))?;
        if pin.as_str() != Some(rev) {
            let span = pin
                .span()
                .context("cannot locate revision in naktam.toml")?;
            edits.push((span, rev));
        }
    }
    if edits.is_empty() {
        return Ok(None);
    }
    // Edit right-to-left so an escaped or multiline string shrinking to a
    // normal commit ID cannot invalidate the remaining source spans.
    edits.sort_unstable_by_key(|(span, _)| std::cmp::Reverse(span.start));
    let mut text = original.to_owned();
    for (span, rev) in edits {
        let quote = if original[span.clone()].starts_with('\'') {
            '\''
        } else {
            '"'
        };
        text.replace_range(span, &format!("{quote}{rev}{quote}"));
    }
    Ok(Some(text))
}

/// Compare the complete set of direct Git pins against the offline baseline.
/// An intermediate graph could split a declaration shared by two packages;
/// only the final graph is resolved, checked and eligible for publication.
pub fn prepare_pin(dir: &Path, pins: &BTreeMap<String, String>, fetch: Fetch) -> Result<Pin> {
    let editor = Editor::open(dir)?;
    let candidate = pin_text(&editor.original, pins)?;
    let mut libraries = Libraries::default();
    let before = locked_graph(&editor.root, &mut libraries)
        .context("checking the current package lock before pinning")?;
    let Some(text) = candidate else {
        return Ok(Pin {
            diff: Diff::default(),
            libraries,
            editor,
            replacement: None,
        });
    };
    drop(libraries);
    let mut after = Graph::default();
    let (lock, libraries) = editor.resolve(&text, fetch, Some(&mut after))?;
    Ok(Pin {
        diff: before.diff(&after),
        libraries,
        editor,
        replacement: Some((text, lock)),
    })
}

struct Editor {
    root: PathBuf,
    original: String,
    #[cfg(unix)]
    _writer: fs::File,
}

impl Editor {
    fn open(dir: &Path) -> Result<Self> {
        let root = dir.canonicalize()?;
        #[cfg(unix)]
        let _writer = writer(&root)?;
        let manifest = root.join(MANIFEST_FILE);
        let lock = root.join(LOCK_FILE);
        ensure!(
            manifest.symlink_metadata()?.is_file(),
            "expected a regular {MANIFEST_FILE}"
        );
        ensure!(
            !lock.is_symlink(),
            "refusing to replace a symbolic link at {LOCK_FILE}"
        );
        let original = fs::read_to_string(&manifest)?;
        parse_manifest(&manifest, &original)?;
        Ok(Self {
            root,
            original,
            #[cfg(unix)]
            _writer,
        })
    }

    fn resolve(
        &self,
        text: &str,
        fetch: Fetch,
        report: Option<&mut Graph>,
    ) -> Result<(LockFile, Libraries)> {
        let package = parse_manifest(&self.root.join(MANIFEST_FILE), text)?;
        let mut libraries = Libraries::default();
        let resolver = Resolver::discover(
            &self.root,
            package,
            &libraries,
            super::Resolution::Update(&fetch),
        )?;
        let ids = resolver.routes(&self.root, None, &mut libraries.origins)?;
        let (graph, _) = resolver.install(&ids, &mut libraries, None)?;
        if let Some(report) = report {
            *report = resolver.report(&ids, &graph, Some(graph.version));
        }
        Ok((graph, libraries))
    }

    fn publish(&self, text: &str, graph: &LockFile) -> Result<()> {
        let manifest = self.root.join(MANIFEST_FILE);
        let lock = self.root.join(LOCK_FILE);
        // Stage both replacements and a rollback copy on the same filesystem.
        // Each rename is atomic, not the pair. Restore the original manifest if
        // the lock cannot be published, including when no lock existed before.
        let staged = stage_lock(&lock, graph)?;
        let stage = |bytes: &str| -> Result<NamedTempFile> {
            let mut file = NamedTempFile::new_in(&self.root)?;
            file.write_all(bytes.as_bytes())?;
            file.as_file()
                .set_permissions(manifest.metadata()?.permissions())?;
            Ok(file)
        };
        let backup = stage(&self.original)?;
        let next = stage(text)?;
        ensure!(
            fs::read_to_string(&manifest)? == self.original,
            "{MANIFEST_FILE} changed during resolution"
        );
        next.persist(&manifest)
            .context("cannot replace naktam.toml")?;
        if let Err(error) = staged.persist(&lock) {
            if let Err(rollback) = backup.persist(&manifest) {
                let (_, path) = rollback.file.keep()?;
                anyhow::bail!(
                    "cannot replace {LOCK_FILE}: {error}; restore {MANIFEST_FILE} from {}",
                    path.display()
                );
            }
            return Err(error).context("cannot replace naktam.package.lock; restored naktam.toml");
        }
        Ok(())
    }
}
