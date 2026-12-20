//! Elaboration and bootstrap of the private Nix interface. The kernel only
//! sees ordinary applications with explicit schema and evidence arguments.
use super::*;
use naktam_syntax::File;

pub(super) struct Interface {
    pub inspection: File,
    pub policy: File,
    pub operations: File,
}

// Resolve the private host signatures and checked policy in the same
// namespace. Their names cannot be referenced or shadowed by user code.
fn build_files() -> anyhow::Result<Interface> {
    use naktam_elab::resolve::{Resolver, declarations};
    let mut files = [
        naktam_syntax::parse(include_str!("inspect.nk"))?,
        naktam_syntax::parse(include_str!("build.nk"))?,
        naktam_syntax::parse(include_str!("host.nk"))?,
    ];
    let mut names: BTreeMap<_, _> = files
        .iter()
        .flat_map(|f| declarations(f, Some("#nix")))
        .collect();
    for n in ["schemaOf", "schemaKeys"] {
        names.insert(n.into(), format!("#row.{n}"));
    }
    let mut resolver = Resolver::new(0, names, BTreeMap::new());
    for file in &mut files {
        resolver.items(file)?;
    }
    let [inspection, policy, operations] = files;
    Ok(Interface {
        inspection,
        policy,
        operations,
    })
}
pub(super) static BUILD: LazyLock<Interface> =
    LazyLock::new(|| build_files().expect("bundled build interface"));

// Input values injected by the evaluator are a map of derivation handles.
pub(super) fn inputs(keys: &[String]) -> Term {
    call(
        "KnownMap",
        [c("Drv"), List(keys.iter().cloned().map(Text).collect())],
    )
}

impl Checker {
    // Select a checked adapter by the optional fields present in the source.
    // For literals its argument type guides empty lists. Infer other specs
    // only once; the elaborated term itself occurs once in the node call.
    pub(super) fn derivation(&mut self, x: &Expr) -> Result<Judgment> {
        let (env, hash, known) = if let E::Record(false, fields) = &x.kind {
            let has = |name: &str| fields.iter().any(|(k, _)| k == name);
            (has("env"), has("sha256"), None)
        } else {
            let (value, ty) = self.judge(x, None)?;
            let ty = self.nf(&ty);
            let ("Record", [Row(fields)]) = ty.named() else {
                return Err(self.error(x, "expected a derivation specification"));
            };
            (
                fields.contains_key("env"),
                fields.contains_key("sha256"),
                Some((value, ty)),
            )
        };
        let name = match (env, hash) {
            (false, false) => "#nix.plain",
            (false, true) => "#nix.fixed",
            (true, false) => "#nix.environment",
            (true, true) => "#nix.fixedEnvironment",
        };
        let mut obligations = vec![];
        let (adapter, ty) =
            self.instantiate(c(name), self.globals[name].ty.clone(), &mut obligations);
        let Pi(Mode::Explicit, _, _, input, request) = ty else {
            unreachable!("checked adapter")
        };
        let value = if let Some((value, ty)) = known {
            if !self.unify(&input, &ty) {
                return Err(self.mismatch(x, &input, &ty));
            }
            value
        } else {
            self.check(x, &input)?
        };
        let (node, ty) = self.instantiate(
            c("#nix.node"),
            self.globals["#nix.node"].ty.clone(),
            &mut obligations,
        );
        let Pi(Mode::Explicit, _, _, domain, result) = ty else {
            unreachable!("checked host signature")
        };
        if !self.unify(&domain, &request) {
            return Err(self.mismatch(x, &domain, &request));
        }
        self.discharge(&obligations, x).map_err(|d| {
            let Some(key) = obligations
                .iter()
                .find_map(|(_, goal)| self.failed_element(goal))
            else {
                return d;
            };
            self.error(
                x,
                format!("invalid or reserved environment variable `{key}`"),
            )
        })?;
        Ok((node.app(adapter.app(value)), *result))
    }
}
