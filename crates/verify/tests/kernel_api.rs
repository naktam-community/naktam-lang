//! An intentionally reviewable snapshot, not a source hash. A new Rust
//! entry point, field, rule method, or normalization hook needs review.
use quote::ToTokens;
use std::{collections::BTreeSet, fs, path::Path};
use syn::{ImplItem, Item, Visibility, visit_mut::VisitMut};

#[derive(Default)]
struct Surface {
    heads: BTreeSet<String>,
}
impl VisitMut for Surface {
    fn visit_attributes_mut(&mut self, attrs: &mut Vec<syn::Attribute>) {
        attrs.retain(|a| !a.path().is_ident("doc"));
    }
    fn visit_block_mut(&mut self, block: &mut syn::Block) {
        syn::visit_mut::visit_block_mut(self, block);
        block.stmts.clear();
    }
    fn visit_lit_str_mut(&mut self, literal: &mut syn::LitStr) {
        let s = literal.value();
        if !s.is_empty() && !s.contains(char::is_whitespace) {
            self.heads.insert(s);
        }
    }
}

fn public(v: &Visibility) -> bool {
    matches!(v, Visibility::Public(_))
}

fn surface(source: &str) -> Vec<String> {
    let mut file = syn::parse_file(source).unwrap();
    let mut snapshot = Surface::default();
    // Do not include local unit-test modules in the rule vocabulary.
    file.items
        .retain(|i| !matches!(i, Item::Mod(m) if m.ident == "tests" && !public(&m.vis)));
    snapshot.visit_file_mut(&mut file);
    let mut lines = vec![];
    lines.push(format!("literals {:?}", snapshot.heads));
    for mut item in file.items {
        match &mut item {
            Item::Use(x) if !public(&x.vis) => continue,
            Item::Fn(x) if !public(&x.vis) => continue,
            Item::Mod(x) if !public(&x.vis) => continue,
            Item::Impl(x) => {
                // Include even private methods on the checker, and the
                // exact trait methods implemented by its environment.
                if x.trait_.is_none()
                    && !matches!(
                        x.self_ty.to_token_stream().to_string().as_str(),
                        "Kernel" | "ReplaySession" | "Trial < '_ >" | "Effect"
                    )
                {
                    x.items.retain(|i| match i {
                        ImplItem::Fn(f) => public(&f.vis),
                        ImplItem::Const(c) => public(&c.vis),
                        _ => true,
                    });
                }
                if x.items.is_empty() && x.trait_.is_none() {
                    continue;
                }
            }
            _ => (),
        }
        let members: Vec<_> = match &mut item {
            Item::Impl(x) => x.items.drain(..).map(|i| i.to_token_stream()).collect(),
            Item::Trait(x) => x.items.drain(..).map(|i| i.to_token_stream()).collect(),
            _ => vec![],
        };
        let mut line = item.to_token_stream().to_string();
        for member in members {
            line.push_str(&format!("\n    {member}"));
        }
        lines.push(line);
    }
    lines.sort();
    lines
}

#[test]
fn reviewed_kernel_surface() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../kernel/src");
    let mut paths = fs::read_dir(dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect::<Vec<_>>();
    paths.sort();
    let mut actual = String::new();
    for path in paths {
        let name = path.file_name().unwrap().to_str().unwrap();
        if matches!(name, "tests.rs" | "testing.rs") {
            continue;
        }
        assert!(name.ends_with(".rs"), "unreviewed kernel module {name}");
        actual.push_str(&format!("\n[{name}]\n"));
        for line in surface(&fs::read_to_string(&path).unwrap()) {
            actual.push_str(&line);
            actual.push('\n');
        }
    }
    for name in ["term.rs", "compact.rs"] {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../core/src")
            .join(name);
        let mut file = syn::parse_file(&fs::read_to_string(path).unwrap()).unwrap();
        Surface::default().visit_file_mut(&mut file);
        actual.push_str(&format!("\n[core/{name}]\n"));
        for item in file.items {
            if let Item::Enum(e) = item
                && public(&e.vis)
            {
                actual.push_str(&format!("{}\n", e.to_token_stream()));
            }
        }
    }
    // Storage is shared by proposals, admissions and exported applications.
    actual.push_str("\n[core/term/spine.rs]\n");
    for line in surface(include_str!("../../core/src/term/spine.rs")) {
        actual.push_str(&line);
        actual.push('\n');
    }
    // Mixed entry replay uses this builder to reconstruct the exact input
    // wiring. Track its exported functions and constructor vocabulary too.
    actual.push_str("\n[core/product.rs]\n");
    for line in surface(include_str!("../../core/src/product.rs")) {
        actual.push_str(&line);
        actual.push('\n');
    }
    assert_eq!(
        actual.trim_start(),
        include_str!("../../kernel/surface.txt"),
        "review kernel changes against AUDIT.md before changing the snapshot"
    );
}

#[test]
fn detects_new_authorities_but_ignores_implementation_edits() {
    let before = surface("impl Kernel { pub fn check() { old() } }");
    assert_eq!(
        before,
        surface("impl Kernel { pub fn check() { improved() } }")
    );
    assert_ne!(
        before,
        surface("impl Kernel { pub fn check() {} pub fn assume() {} }")
    );
    assert_ne!(
        before,
        surface(r##"impl Kernel { pub fn check() { if head == "#oracle" { return; } } }"##)
    );
    assert_ne!(
        surface("pub struct Submission { pub t: Term }"),
        surface("pub struct Submission { pub t: Term, pub solved: bool }")
    );
    assert_ne!(
        surface("impl Normalize for Environment {}"),
        surface("impl Normalize for Environment { fn equation() {} }")
    );
}
