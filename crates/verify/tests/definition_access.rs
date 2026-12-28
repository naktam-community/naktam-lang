//! State, Environment and Submission expose raw maps at the frozen boundary. Within
//! the two implementations, adding another access must be an explicit review
//! decision: a read missing from both the warm and cold traces can look valid.
use quote::ToTokens;
use std::{fs, path::Path};
use syn::{
    Expr, Member,
    buffer::{Cursor, TokenBuffer},
    ext::IdentExt,
    visit_mut::{self, VisitMut},
};

fn named(field: &Member, map: &str) -> bool {
    matches!(field, Member::Named(n) if n.unraw() == map)
}

// A macro can take a field access, a pattern or just an identifier. Inspect
// nested token groups too, but not string literals, documentation or comments.
fn mentions_map(mut cursor: Cursor<'_>, map: &str) -> bool {
    while !cursor.eof() {
        if let Some((group, _, _, next)) = cursor.any_group() {
            if mentions_map(group, map) {
                return true;
            }
            cursor = next;
        } else {
            if cursor.ident().is_some_and(|(name, _)| name.unraw() == map) {
                return true;
            }
            cursor = cursor.token_tree().unwrap().1;
        }
    }
    false
}

#[derive(Default)]
struct Accesses {
    map: &'static str,
    method: String,
    sites: Vec<String>,
}

impl Accesses {
    fn site(&mut self, node: &impl ToTokens) {
        self.sites
            .push(format!("{}: {}", self.method, node.to_token_stream()));
    }
}

impl VisitMut for Accesses {
    fn visit_item_mod_mut(&mut self, item: &mut syn::ItemMod) {
        if !item.attrs.iter().any(|a| {
            a.path().is_ident("cfg") && a.parse_args::<syn::Ident>().is_ok_and(|i| i == "test")
        }) {
            visit_mut::visit_item_mod_mut(self, item);
        }
    }
    fn visit_impl_item_fn_mut(&mut self, item: &mut syn::ImplItemFn) {
        self.method = item.sig.ident.to_string();
        visit_mut::visit_impl_item_fn_mut(self, item);
        self.method.clear();
    }
    fn visit_trait_item_fn_mut(&mut self, item: &mut syn::TraitItemFn) {
        self.method = item.sig.ident.to_string();
        visit_mut::visit_trait_item_fn_mut(self, item);
        self.method.clear();
    }
    fn visit_expr_method_call_mut(&mut self, call: &mut syn::ExprMethodCall) {
        if matches!(&*call.receiver, Expr::Field(f) if named(&f.member, self.map)) {
            self.site(call);
        } else {
            visit_mut::visit_expr_method_call_mut(self, call);
        }
    }
    fn visit_field_value_mut(&mut self, field: &mut syn::FieldValue) {
        if named(&field.member, self.map) {
            self.site(field);
        } else {
            visit_mut::visit_field_value_mut(self, field);
        }
    }
    fn visit_field_mut(&mut self, field: &mut syn::Field) {
        // Field declarations are covered by the kernel surface snapshot.
        if !field.ident.as_ref().is_some_and(|n| n.unraw() == self.map) {
            visit_mut::visit_field_mut(self, field);
        }
    }
    fn visit_ident_mut(&mut self, ident: &mut syn::Ident) {
        // Includes indexing, borrowing, moving and pattern destructuring.
        if ident.unraw() == self.map {
            self.site(ident);
        }
    }
    fn visit_macro_mut(&mut self, mac: &mut syn::Macro) {
        if mentions_map(TokenBuffer::new2(mac.tokens.clone()).begin(), self.map) {
            self.site(mac);
        }
    }
}

fn inventory(source: &str, map: &'static str) -> Vec<String> {
    let mut accesses = Accesses {
        map,
        ..Accesses::default()
    };
    accesses.visit_file_mut(&mut syn::parse_file(source).unwrap());
    accesses.sites
}

fn scan(dir: &Path, root: &Path, map: &'static str, sites: &mut Vec<String>) {
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let relative = path.strip_prefix(root).unwrap().to_str().unwrap();
        // External fixture modules only. Inline test modules are skipped above.
        if matches!(
            relative,
            "kernel/src/tests.rs"
                | "verify/src/audit.rs"
                | "verify/src/kernel.rs"
                | "verify/src/kernel"
        ) {
            continue;
        }
        if path.is_dir() {
            scan(&path, root, map, sites);
        } else if path.extension().is_some_and(|e| e == "rs") {
            for site in inventory(&fs::read_to_string(&path).unwrap(), map) {
                sites.push(format!("{relative} {site}"));
            }
        }
    }
}

#[test]
fn direct_access_is_limited_to_reviewed_sites() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let mut sites = vec![];
    for dir in ["kernel/src", "verify/src"] {
        scan(&root.join(dir), root, "defs", &mut sites);
    }
    sites.sort(); // Keep duplicates: even a second identical access needs review.
    let expected = [
        "kernel/src/data.rs data: self . env . defs . insert (elim . clone () , body)",
        "kernel/src/lib.rs declaration: core . defs . get (n)",
        "kernel/src/lib.rs declaration: self . env . defs . insert (n . clone () , body . clone ())",
        "kernel/src/lib.rs recheck: self . env . state . defs . into_iter ()",
        "kernel/src/lib.rs recheck_sealed: self . env . defs . remove (name)",
        "kernel/src/lib.rs replay: core . defs . values ()",
        "kernel/src/lib.rs snapshot: defs : self . defs . clone ()",
        "kernel/src/normalize.rs reduce: self . defs . contains_key (n)",
        "kernel/src/representation.rs lookup_body: self . defs . get (name)",
        "verify/src/bodies.rs contains: self . 0 . defs . contains_key (name)",
        "verify/src/bodies.rs define: self . defs . insert (name , term)",
        "verify/src/bodies.rs get: # [cfg (not (test))] self . 0 . defs . get (name)",
        "verify/src/contracts.rs check_pairs: self . defs . keys ()",
        "verify/src/submit.rs submission_from: defs : & state . defs",
    ];
    assert_eq!(
        sites, expected,
        "route elaboration reads through Bodies or State::lookup_body"
    );
}

#[test]
fn candidate_type_reads_go_through_global_type() {
    // Only global_type and infer's domain-only contains_key are reachable
    // during a candidate. Declaration installation and export are replay-only.
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let mut sites = vec![];
    scan(&root.join("kernel/src"), root, "globals", &mut sites);
    sites.sort();
    let expected = [
        "kernel/src/data.rs data: ensure ! (! self . env . globals . contains_key (name) , \"duplicate family `{name}`\")",
        "kernel/src/data.rs data: ensure ! (repeated || ! self . env . globals . contains_key (ctor) , \"duplicate constructor `{ctor}`\")",
        "kernel/src/data.rs data: self . env . globals . get (& elim)",
        "kernel/src/data.rs data: self . env . globals . insert (elim . clone () , ty . clone ())",
        "kernel/src/data.rs declare: self . env . globals . contains_key (name)",
        "kernel/src/data.rs declare: self . env . globals . get (name)",
        "kernel/src/data.rs declare: self . env . globals . insert (name . into () , ty . clone ())",
        "kernel/src/lib.rs declaration: ensure ! (! self . env . globals . contains_key (n) , \"cannot redefine `{n}`\")",
        "kernel/src/lib.rs declaration: self . env . globals . insert (n . clone () , ty . clone ())",
        "kernel/src/lib.rs entry: ensure ! (slots . iter () . all (| s | ! self . env . globals . contains_key (s)) , \"reserved input slot\")",
        "kernel/src/lib.rs entry: self . env . globals . insert (slot . clone () , input_handle (stores . contains_key (key)))",
        "kernel/src/lib.rs entry: self . env . globals . remove (& slot)",
        "kernel/src/lib.rs global_type: self . globals . get (name)",
        "kernel/src/lib.rs host: self . env . globals . insert (name . into () , ty . clone ())",
        "kernel/src/lib.rs infer: self . env . globals . contains_key (n)",
        "kernel/src/lib.rs interface_sort: ensure ! (! self . env . globals . contains_key (name) , \"duplicate declaration\")",
        "kernel/src/lib.rs new: globals",
        "kernel/src/lib.rs new: globals",
        "kernel/src/lib.rs recheck: globals",
        "kernel/src/lib.rs recheck_sealed: opaque . env . globals . insert (name . clone () , ty . clone ())",
        "kernel/src/lib.rs recheck_sealed: self . env . globals . clone ()",
        "kernel/src/testing.rs : globals : BTreeMap :: new ()",
    ];
    assert_eq!(sites, expected, "review kernel global type accesses");
}

#[test]
fn rejects_unobserved_lookups_aliases_and_macros() {
    for expr in [
        "s.defs.get(k)",
        "&s.defs[k]",
        "s.defs.values()",
        "escape(&s.defs)",
        "{let State { defs: d, .. } = s; d}",
        "s.r#defs",
        "inspect!([&s.defs])",
    ] {
        let source = format!("fn bypass() {{ {expr}; }}");
        for map in ["defs", "globals"] {
            let source = source.replace("defs", map);
            assert!(!inventory(&source, map).is_empty(), "missed {source}");
        }
    }
    assert!(
        inventory(
            r#"fn ok() { Bodies::new(s).get(k); log!("s.defs"); }"#,
            "defs"
        )
        .is_empty()
    );
}
