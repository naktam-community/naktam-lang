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
        "kernel/src/lib.rs export: self . env . state . defs . into_iter ()",
        "kernel/src/lib.rs recheck_sealed: self . env . defs . remove (name)",
        "kernel/src/lib.rs replay: core . defs . values ()",
        "kernel/src/lib.rs snapshot: defs : self . defs . clone ()",
        // Scan admitted terms only after all header judgments are complete.
        "kernel/src/lib.rs validate_export: self . env . defs . values ()",
        "kernel/src/normalize.rs compute: self . defs . contains_key (n)",
        "kernel/src/representation.rs lookup_body: self . defs . get (name)",
        // Reinstatement compares the complete submitted body and installs
        // the previously checked one, never arbitrary proposed definitions.
        "kernel/src/session.rs capture: defs",
        // One-time maximum fixed ID of the trusted seed, outside replay.
        "kernel/src/session.rs new: seed . env . defs . values ()",
        "kernel/src/session.rs restore: core . defs . get (name)",
        "kernel/src/session.rs restore: kernel . env . defs . insert (name . clone () , body . clone ())",
        "verify/src/bodies.rs contains: self . 0 . defs . contains_key (name)",
        "verify/src/bodies.rs define: self . defs . insert (name , term)",
        "verify/src/bodies.rs get: # [cfg (not (test))] self . 0 . defs . get (name)",
        "verify/src/contracts.rs check_pairs: self . defs . keys ()",
        // Negative control mutating a private checkpoint, not a production read.
        "verify/src/session/tests.rs : session . last . as_mut () . unwrap () . state . defs . insert (\"lemma\" . into () , Nat (7u32 . into ()))",
        "verify/src/submit.rs submission_from: defs : & state . defs",
    ];
    assert_eq!(
        sites, expected,
        "route elaboration reads through Bodies or State::lookup_body"
    );
}

#[test]
fn candidate_type_reads_go_through_global_type() {
    // Only global_type is reachable during a candidate, including when
    // inference checks if an application head might be a primitive.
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
        "kernel/src/lib.rs export: globals",
        "kernel/src/lib.rs global_type: self . globals . get (name)",
        "kernel/src/lib.rs host: self . env . globals . insert (name . into () , ty . clone ())",
        "kernel/src/lib.rs interface_sort: ensure ! (! self . env . globals . contains_key (name) , \"duplicate declaration\")",
        "kernel/src/lib.rs new: globals",
        "kernel/src/lib.rs new: globals",
        "kernel/src/lib.rs recheck_sealed: opaque . env . globals . insert (name . clone () , ty . clone ())",
        "kernel/src/lib.rs recheck_sealed: self . env . globals . clone ()",
        "kernel/src/lib.rs validate_export: self . env . globals . contains_key (n)",
        "kernel/src/lib.rs validate_export: self . env . globals . values ()",
        "kernel/src/session.rs capture: globals",
        "kernel/src/session.rs new: seed . env . globals . values ()",
        "kernel/src/session.rs restore: kernel . env . globals . insert (name . clone () , ty . clone ())",
        "kernel/src/session.rs run: self . seed . env . globals . clone ()",
        "kernel/src/testing.rs : globals : BTreeMap :: new ()",
    ];
    assert_eq!(sites, expected, "review kernel global type accesses");
}

#[test]
fn branch_and_constructor_lookups_are_observed() {
    // A branch name can change independently of a family's type. Membership
    // of families and recursors remains fixed, but not that of constructors.
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let mut sites = vec![];
    for map in ["constructors", "families", "recursors"] {
        for dir in ["kernel/src", "verify/src"] {
            scan(&root.join(dir), root, map, &mut sites);
        }
    }
    sites.sort();
    let expected = [
        "kernel/src/data.rs data: constructors : vec ! []",
        "kernel/src/data.rs data: ensure ! (core . recursors . get (& elim) == Some (& layout) , \"incorrect layout for `{elim}`\")",
        "kernel/src/data.rs data: ensure ! (repeated && self . env . recursors . get (& elim) == Some (& layout) , \"duplicate or changed eliminator `{elim}`\")",
        "kernel/src/data.rs data: family . constructors . iter ()",
        "kernel/src/data.rs data: family . constructors . push (Constructor { name : ctor , fields , result , })",
        "kernel/src/data.rs data: self . env . constructors . insert (ctor . clone () , slots)",
        "kernel/src/data.rs data: self . env . families . get (name)",
        "kernel/src/data.rs data: self . env . families . insert (name . into () , branches . iter () . map (| (k , _) | k . clone ()) . collect () ,)",
        "kernel/src/data.rs data: self . env . recursors . insert (elim , layout)",
        "kernel/src/data.rs interface: constructors",
        "kernel/src/lib.rs export: constructors",
        "kernel/src/lib.rs export: recursors : self . env . state . recursors",
        "kernel/src/lib.rs lookup_constructor: self . constructors . get (name)",
        "kernel/src/lib.rs lookup_recursor: self . recursors . get (name)",
        "kernel/src/lib.rs snapshot: constructors : self . constructors . clone ()",
        "kernel/src/lib.rs snapshot: families : self . families . clone ()",
        "kernel/src/lib.rs snapshot: recursors : self . recursors . clone ()",
        "kernel/src/normalize.rs compute: self . families . contains_key (name)",
        "kernel/src/session.rs capture: core . recursors . get (& name)",
        "kernel/src/testing.rs : env . families . contains_key (CONS)",
        "kernel/src/testing.rs : env . families . contains_key (name)",
        "kernel/src/testing.rs : env . recursors . contains_key (CONS)",
        "kernel/src/testing.rs : env . recursors . contains_key (name)",
        "kernel/src/testing.rs : state . families . get (name)",
        "verify/src/indices.rs disjoint: self . families . contains_key (f)",
        "verify/src/indices.rs invert: env . families . contains_key (f)",
        "verify/src/inductive.rs constructor_slots: self . constructors . get (name)",
        "verify/src/inductive.rs family_branches: self . families . get (name)",
        "verify/src/inductive.rs inductive: constructors",
        "verify/src/inductive.rs inductive: constructors",
        "verify/src/inductive.rs inductive: constructors",
        "verify/src/inductive.rs inductive: self . constructors . insert (ctor . clone () , slots)",
        "verify/src/inductive.rs inductive: self . families . insert (n . into () , ctors . iter () . map (| x | x . 0 . clone ()) . collect ())",
        "verify/src/inductive.rs inductive: self . recursors . insert (name , layout)",
        "verify/src/inductive.rs recursor_layout: # [cfg (not (test))] self . recursors . get (name)",
        "verify/src/infer.rs guide_result: matches ! (&** f , Const (n) if n == \"KnownMap\" || self . families . contains_key (n))",
        "verify/src/infer.rs has_predicate_parameter: self . families . contains_key (family)",
        "verify/src/lib.rs check_host_layouts: anyhow :: ensure ! (self . families . get (family) . is_some_and (| cs | cs == & ctors) , \"invalid {family} layout\")",
        "verify/src/lib.rs recursors: recursors",
        "verify/src/lib.rs recursors: recursors",
        "verify/src/lower.rs compile_match: self . recursors . contains_key (& kind . name (domain . named () . 0))",
        // Copy matched layouts into the elaborator only. A changed data
        // header invalidates dependent modules; the kernel regenerates it.
        "verify/src/session.rs : s . constructors . insert (ctor . clone () , state . constructors [ctor] . clone ())",
        "verify/src/session.rs : s . families . contains_key (name)",
        "verify/src/session.rs : s . families . insert (name . clone () , state . families [name] . clone ())",
        "verify/src/session.rs : s . recursors . contains_key (& k)",
        "verify/src/session.rs : s . recursors . insert (k , layout . clone ())",
        "verify/src/session.rs : state . recursors . get (& k)",
        // External test compares exported layouts after full vs resumed replay.
        "verify/src/session/tests.rs : assert_eq ! (warm . core . recursors , cold . core . recursors)",
        // Isolation test mutates a detached source Program, not a checked layout.
        "verify/src/session/tests.rs : edited . constructors . clear ()",
        "verify/src/submit.rs submission_from: recursors : & state . recursors",
    ];
    assert_eq!(sites, expected, "review layout accesses");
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
        for map in [
            "defs",
            "globals",
            "constructors",
            "families",
            "recursors",
            "signatures",
        ] {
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

#[test]
fn kernel_signature_access_is_limited_to_reviewed_sites() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let mut sites = vec![];
    scan(&root.join("kernel/src"), root, "signatures", &mut sites);
    sites.sort();
    // Replay observes the entire prior binding at every possible write,
    // including signatures for constructor, family and definition names.
    let expected = [
        "kernel/src/data.rs data: self . env . signatures . contains_key (name)",
        "kernel/src/data.rs declare: self . env . signatures . get (name)",
        "kernel/src/lib.rs declaration: core . signatures . get (n)",
        "kernel/src/lib.rs declaration: s . env . signatures . get (n)",
        "kernel/src/lib.rs declaration: self . env . signatures . insert (n . clone () , ty . clone ())",
        "kernel/src/lib.rs recheck_sealed: self . env . signatures . remove (name)",
        "kernel/src/lib.rs replay: core . signatures . values ()",
        "kernel/src/session.rs capture: signatures",
        "kernel/src/session.rs restore: core . signatures . get (name)",
        "kernel/src/session.rs restore: kernel . env . signatures . insert (name . clone () , ty . clone ())",
    ];
    assert_eq!(sites, expected, "review prior signature access");
}

#[test]
fn declaration_scopes_cover_every_local_substitution_change() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let mut sites = vec![];
    for map in ["let_values", "solutions", "header_reductions"] {
        for dir in ["kernel/src", "verify/src"] {
            scan(&root.join(dir), root, map, &mut sites);
        }
    }
    sites.sort();
    let expected = [
        "kernel/src/lib.rs bind_let: self . let_values . insert (id , value)",
        "kernel/src/lib.rs in_declaration: header_reductions",
        "kernel/src/lib.rs in_declaration: header_reductions",
        "kernel/src/lib.rs invalidate_reductions: header_reductions",
        "kernel/src/lib.rs pop_let: self . let_values . remove (& id)",
        "kernel/src/lib.rs restore_lets: let_values",
        "kernel/src/lib.rs validate_export: self . env . let_values . is_empty ()",
        "kernel/src/normalize.rs : header_reductions",
        "kernel/src/normalize.rs compute: self . let_values . contains_key (i)",
        "kernel/src/normalize.rs compute: self . let_values . get (i)",
        "kernel/src/normalize.rs compute: self . let_values . get (i)",
        "kernel/src/normalize.rs large: self . let_values . contains_key (& i)",
        "kernel/src/session.rs record: kernel . env . let_values . is_empty ()",
        "verify/src/evidence.rs resolve: self . let_values . clone ()",
        "verify/src/inductive.rs matching: self . let_values . clone ()",
        "verify/src/infer.rs check_argument: self . solutions . contains_key (id)",
        "verify/src/infer.rs guide_result: self . solutions . contains_key (i)",
        "verify/src/infer/unify.rs infer_predicate: self . solutions . contains_key (p)",
        "verify/src/infer/unify.rs unify: self . solutions . contains_key (i)",
        "verify/src/infer/unify.rs unify: self . solutions . get (i)",
        "verify/src/normalize.rs assign: solutions",
        "verify/src/normalize.rs in_declaration: header_reductions",
        "verify/src/normalize.rs in_declaration: header_reductions",
        "verify/src/normalize.rs solution: self . solutions . get (id)",
        "verify/src/records.rs input_block: let_values",
    ];
    assert_eq!(
        sites, expected,
        "review declaration scope and substitution access"
    );
}
