mod abi;
use anyhow::Result;
use naktam_verify::{Verified, verify};

fn checked(s: &str) -> Result<Verified> {
    verify(naktam_db::compile(s.into(), vec![])?)
}
fn eval(s: &str) -> String {
    naktam_eval::evaluate(&checked(s).unwrap()).unwrap()
}

// cargo xtask crosscheck appends actual execution results to the logical fixtures.
fn formal_case(line: std::fmt::Arguments<'_>) {
    use std::io::Write;
    if let Some(path) = std::env::var_os("NAKTAM_FORMAL_CASES") {
        let mut file = std::fs::OpenOptions::new().append(true).open(path).unwrap();
        writeln!(file, "{line}").unwrap();
    }
}

#[test]
fn prelude_definitions_compute_in_conversion_and_at_runtime() {
    let src = r#"
same : (x : Nat) -> (n : Nat) -> ?{n > 0} -> divide x n === (x / n)
same = x => n => Refl
quotient = divide 21
get : Maybe Nat -> Nat
get = foldMaybe 0 (x => x)
p : get (Just (quotient 3)) === foldBool 8 7 False
p = Refl
q : (b : Bool) -> b === b
q = inductBool (b => b === b) Refl Refl
main = [get Nothing, get (Just (quotient 3)), recBool (b => Nat) 8 7 True]
"#;
    let v = checked(src).unwrap();
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "[0, 7, 8]");
    assert!(v.definitions()["divide"].references_global("#nat.quotient"));
    assert!(v.definitions()["divide"].references_global("#order.nonzero"));
    assert!(!v.definitions().contains_key("sym"));
    assert!(!v.types.contains_key("divide"));
    assert!(checked("quotient = divide 21\nmain = quotient 0").is_err());
    assert!(checked("Maybe ::= a => { Nothing : Maybe a; Just : Nat -> Maybe a; }").is_err());
    assert!(checked("Bool ::= { True : Bool; False : Bool; Other : Bool; }").is_err());
}

#[test]
fn compact_integers_agree_with_unoptimized_naktam_arithmetic() {
    // The named copy receives no shortcuts in normalization or evaluation.
    let defs = include_str!("../../verify/src/naturals.nk");
    let src = format!(
        r"{defs}
ordinary : Nat -> Nat -> List Nat
ordinary = x => y => [add x y, multiply x y, subtract x y]
compact : Nat -> Nat -> List Nat
compact = x => y => [x + y, x * y, x - y]
cases : (Nat -> Nat -> List Nat) -> List (List Nat)
cases = f => [f 0 0, f 0 3, f 3 0, f 2 3, f 4 2]
agreement : cases ordinary === cases compact
agreement = Refl
cancel : (x : Nat) -> (y : Nat) -> NatSucc x - NatSucc y === x - y
cancel = x => y => Refl
one : (x : Nat) -> x * 1 === x
one = x => Refl
big = 1000000000000000000000000000000
square : big * big === 1000000000000000000000000000000000000000000000000000000000000
square = Refl
main = {{ same = cases ordinary == cases compact, large = (big + 1) * big - big * big }}"
    );
    let v = checked(&src).unwrap();
    for op in ["+", "*", "-", "add", "multiply", "subtract"] {
        assert!(!v.definitions()[op].references_global(op));
        assert!(v.definitions()[op].references_global("recNat"));
        assert_eq!(
            v.integer_operation(op).is_some(),
            matches!(op, "+" | "*" | "-")
        );
    }
    assert!(!v.definitions().contains_key("subtractSelf"));
    assert_eq!(
        naktam_eval::evaluate(&v).unwrap(),
        "{ large = 1000000000000000000000000000000, same = True }"
    );
}

#[test]
fn division_matches_an_ordinary_copy_of_the_checked_countdown() {
    let worker = include_str!("../../verify/src/arithmetic.nk");
    let src = format!(
        r"{worker}
positive : Nat -> Prop
positive = \{{ NatZero => (r : Prop) -> r; NatSucc n => 0 === 0; }}
nz : (k : Nat) -> (NatSucc k === 0) -> (r : Prop) -> r
nz = k => eq => rewrite positive eq Refl
ordinary : Nat -> Nat -> Nat
ordinary = x => k => quotient x (NatSucc k) (nz k) k
fast : Nat -> Nat -> Nat
fast = x => k => x / NatSucc k
cases : (Nat -> Nat -> Nat) -> List Nat
cases = f => [f 0 0, f 5 0, f 2 2, f 3 2, f 4 2, f 8 2, f 11 3]
agree : cases ordinary === cases fast
agree = Refl
big = 1000000000000000000000000000000
large : (big * big + 1) / big === big
large = Refl
main = {{ same = cases ordinary == cases fast, large = (big * big + 1) / big }}"
    );
    let v = checked(&src).unwrap();
    for name in ["#nat.quotient", "quotient"] {
        assert!(!v.definitions()[name].references_global(name));
        assert!(v.definitions()[name].references_global("recNat"));
        assert!(!v.host_layouts().contains_key(name));
        assert_eq!(v.integer_operation(name).is_some(), name == "#nat.quotient");
    }
    assert_eq!(
        naktam_eval::evaluate(&v).unwrap(),
        "{ large = 1000000000000000000000000000000, same = True }"
    );
}

#[test]
fn checked_laws_can_expose_dependent_functions_and_propositions() {
    let src = r"Result : Nat -> Type
Result = \{ NatZero => Nat -> Nat; NatSucc n => Nat; }
f : (n : Nat) -> Result (n - n)
f = n => x => x
g : (n : Nat) -> Nat
g = n => f n 4
P : Nat -> Prop
P = \{ NatZero => 0 === 0; NatSucc n => 0 === 1; }
proof : (x : Nat) -> P (x - x)
proof = x => Refl
main = g 3";
    assert_eq!(naktam_eval::evaluate(&checked(src).unwrap()).unwrap(), "4");
}

#[test]
fn arithmetic_operators_use_global_telescopes_without_reserving_local_names() {
    let src = r#"nonzero = n => n
quotient = n => n + 3
f : (divide : Nat -> Nat -> Nat) -> Nat
f = divide => (21 / 3) + divide 2 5
main = f (x => y => quotient (nonzero (x * y)))"#;
    assert_eq!(eval(src), "20");
    assert!(checked(&src.replace("21 / 3", "21 / 0")).is_err());
    assert!(!naktam_verify::prelude_names().iter().any(|n| matches!(
        n.as_str(),
        "+" | "-" | "*" | "/" | ">" | "<" | ">=" | "<=" | "quotient" | "nonzero"
    )));
}

#[test]
fn packages_are_known_maps_with_checked_keys_and_values() {
    let src = r#"!{ Object = "Std/Object.nk" }
replace : Packages ["cc"] -> KnownMap Object.ProducerRef ["cc"]
replace = p => override p { cc = p.cc }
main = foldMaybe 0 (d => 1) ((replace p)["cc"])
"#;
    let run = |s: &str| abi::verify_map(s, vec!["cc".into()]);
    assert_eq!(naktam_eval::evaluate(&run(src).unwrap()).unwrap(), "1");
    assert!(abi::verify_map(src, vec![]).is_err());
    assert!(run(&src.replace("cc =", "missing =")).is_err());
    assert!(run(&src.replace("p.cc", "1")).is_err());
    assert!(
        run(r#"read : KnownMap Nat ["cc"] -> Nat
read = q => q.cc
main = read p"#)
        .is_err()
    );
}

#[test]
fn host_boundaries_keep_product_types_in_user_code() {
    let src = r#"PairRow = { first : Nat, second : Bool }
pair : Build PairRow
pair = independent (pure 7) (pure True)
replace : KnownMap PairRow ["x"] -> KnownMap PairRow ["x"]
replace = m => override m { x = { first = 42, second = True } }
token = { name = "", op = "const", value = 7 }
code : List { name : Text, params : List Text, body : List { op : Text, name : Text, value : Nat } }
code = [{ name = "main", params = [], body = [token, { op = "return", name = "", value = 0 }] }]
compile = linuxX86_64 0
image = compile code
main : { image : NativeImage, args : List Text }
main = { image = image, args = [] }"#;
    let v = checked(src).unwrap();
    assert!(v.definitions()["pair"].references_global("independent"));
    assert_eq!(v.host_layouts()["independent"], [false, false, true, true]);
    // Both runtimes build the same cells as literals, including hidden slots.
    assert_eq!(v.layouts()["#product.Wrap"], [false, false, true]);
    assert_eq!(
        v.layouts()["#product.Cons"],
        [false, false, false, true, true]
    );
    assert!(v.layouts()["#product.Nil"].is_empty());
    assert!(v.definitions()["compile"].references_global("linuxX86_64"));
    assert!(v.definitions()["code"].references_global("#product.Wrap"));
    assert!(v.definitions()["token"].references_global("#product.Wrap"));
    for adapter in [
        "#abi.both",
        "#abi.compile",
        "#abi.map",
        "#machine.routine",
        "#machine.token",
    ] {
        assert!(!v.definitions().contains_key(adapter));
    }
    assert!(v.definitions()["replace"].references_global("#map.replace"));
    assert_eq!(v.host_layouts()["linuxX86_64"], [true, true]);
    let (image, args) = naktam_eval::executable(&v).unwrap();
    assert!(image.starts_with(b"\x7fELF") && args.is_empty());
    assert!(checked(&src.replace("value = 7", "value = True")).is_err());
    assert!(checked(&src.replace("first = 42", "first = False")).is_err());
}

#[test]
fn partial_output_calls_share_their_producer_and_preserve_context() {
    use naktam_eval::{Export, Part, Ref};
    let v = checked(r#"!{ B = "Std/Build.nk" }
lib = B.allocate evidence { name = "lib", system = "os", builder = "x", args = [], outputs = ["dev", "out"] }
select = output lib
headers = select "dev"
app = B.allocate evidence { name = "app", system = "os", builder = "x", args = [headers.path, (select "out").path] }
main = pure { headers = headers, app = app }"#).unwrap();
    assert_eq!(v.host_layouts()["output"], [true, true]);
    let full = naktam_eval::graph(&v).unwrap();
    assert_eq!(
        full.outputs["headers"],
        Export::Selected {
            drv: Ref::Node(0),
            name: "dev".into()
        }
    );
    for g in [full, naktam_eval::selected_graph(&v, "app").unwrap()] {
        assert_eq!(g.nodes.len(), 2);
        assert_eq!(
            g.nodes[1].args,
            [
                vec![Part::Named {
                    drv: Ref::Node(0),
                    name: "dev".into()
                }],
                vec![Part::Output(Ref::Node(0))],
            ]
        );
    }
}

#[test]
fn map_interfaces_preserve_typed_indices_without_running_them() {
    let src = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk" }
keys : Nat -> List Text
keys = \{ NatZero => ["a"]; NatSucc n => ["b"]; }
Tools : Nat -> Type
Tools = n => Packages (keys (n / 2))
read : (n : Nat) -> Tools n -> Maybe Object.ProducerRef
read = n => p => p["x"]
update : (n : Nat) -> ?{Member "a" (keys (n / 2))} -> Tools n -> Tools n
update = n => p => override p { a = p.a }
manifest : Object.ProducerRef -> List Text
manifest = d => ["a"]
run : Packages (manifest (B.allocate evidence { name = "index", system = "os", builder = "x", args = [] })) -> { default : Object.ProducerRef }
run = p => { default = (override p { a = (update 0 p).a }).a }
main = pure (run p)"#;
    let v = abi::verify_map(src, vec!["a".into()]).unwrap();
    let graph = naktam_eval::graph(&v).unwrap();
    assert!(graph.nodes.is_empty());
    assert!(v.definitions()["run"].references_global("manifest"));
    assert_eq!(
        graph.outputs["default"],
        naktam_eval::Ref::Input("a".into())
    );
    assert_eq!(
        v.host_layouts()["#map.probe"],
        [false, false, true, true, true, true, true]
    );
    for adapter in ["#map.get", "#map.lookup"] {
        assert!(!v.host_layouts().contains_key(adapter));
        assert!(v.definitions()[adapter].references_global("#map.probe"));
    }
    assert!(v.definitions()["#map.get"].references_global("#map.foldVoid"));
    assert!(v.definitions()["#map.lookup"].references_global("Just"));
    assert!(v.definitions()["#map.lookup"].references_global("Nothing"));
    assert!(v.definitions()["read"].references_global("#map.probe"));
    assert!(v.definitions()["update"].references_global("#map.probe"));
    assert_eq!(
        v.host_layouts()["#map.replace"],
        [false, false, false, false, true, true]
    );
    assert!(v.definitions()["read"].references_global("Just"));
    assert!(v.definitions()["update"].references_global("#map.replace"));
    assert!(v.definitions()["update"].references_global("#product.Wrap"));
    assert!(!v.definitions()["update"].references_global("Record"));
    for old in ["#map.Existing", "#map.Uniform"] {
        assert!(!v.definitions().contains_key(old));
    }
    assert!(v.definitions()["update"].references_global("#map.foldVoid"));
}

#[test]
fn known_map_replace_accepts_a_proven_key_but_lookup_needs_no_proof() {
    let src = r#"!{ Object = "Std/Object.nk", K = "Std/KnownMap.nk" }
redirect : @{ks : List Text} -> (key : Text) -> ?{Member key ks} -> Object.ProducerRef -> Packages ks -> Packages ks
redirect = key => d => p => K.replace key d p
main = {
  changed = redirect "a" p.b p;
  read = (k : Text) => foldMaybe p.a (v => v) (K.lookup k changed);
  pure { hit = read "a", miss = read "missing", original = p.a }
}"#;
    let run = |s: &str| abi::verify_map(s, vec!["a".into(), "b".into()]);
    let graph = naktam_eval::graph(&run(src).unwrap()).unwrap();
    assert_eq!(graph.outputs["hit"], graph.inputs["b"]);
    assert_eq!(graph.outputs["miss"], graph.inputs["a"]);
    assert_eq!(graph.outputs["original"], graph.inputs["a"]);
    for bad in [
        src.replace("?{Member key ks} -> ", ""),
        src.replace("redirect \"a\"", "redirect \"missing\""),
    ] {
        let error = run(&bad).unwrap_err();
        assert!(error.to_string().contains("Member"), "{error}");
    }
}

#[test]
fn known_map_patches_check_values_in_context_and_preserve_sharing() {
    let src = r#"!{ B = "Std/Build.nk" }
functions : KnownMap (Nat -> Nat) ["f"] -> KnownMap (Nat -> Nat) ["f"]
functions = m => override m { f = x => x + 1 }
lists : KnownMap (List Text) ["xs"] -> KnownMap (List Text) ["xs"]
lists = m => override m { xs = [] }
make = (name : Text) => B.allocate evidence { name = name, system = "os", builder = "x", args = [] }
main = {
  shared = make "shared";
  patch = { a = shared, b = shared, c = make "unused" };
  m = override p patch;
  pure { left = m.a, right = m.b, original = p.a }
}"#;
    let run = |s: &str| abi::verify_map(s, vec!["a".into(), "b".into(), "c".into()]);
    let v = run(src).unwrap();
    let graph = naktam_eval::graph(&v).unwrap();
    assert_eq!(graph.outputs["left"], graph.outputs["right"]);
    assert_eq!(graph.outputs["original"], graph.inputs["a"]);
    let selected = naktam_eval::selected_graph(&v, "left").unwrap();
    assert_eq!(selected.nodes.len(), 1);
    assert_eq!(selected.nodes[0].name, "shared");
    assert!(run(&src.replace("c = make", "d = make")).is_err());
    assert!(run(&src.replace("b = shared", "b = 1")).is_err());
    assert!(run(&src.replace("xs = []", "xs = [42]")).is_err());
}

#[test]
fn wide_map_patches_follow_both_branches_of_the_product() {
    // A linear fold of the flattened first half would exceed conversion depth.
    let keys: Vec<_> = (0..128).map(|i| format!("k{i:03}")).collect();
    let fields = keys
        .iter()
        .zip(keys.iter().rev())
        .map(|(k, v)| format!("{k} = p.{v}"))
        .collect::<Vec<_>>()
        .join(", ");
    let src = format!("main = pure (override p {{ {fields} }})");
    let v = abi::verify_map(&src, keys.clone()).unwrap();
    assert!(v.definitions()["main"].references_global("#product.Branch"));
    let graph = naktam_eval::graph(&v).unwrap();
    for (k, v) in keys.iter().zip(keys.iter().rev()) {
        assert_eq!(graph.outputs[k], graph.inputs[v]);
    }
}

#[test]
fn formal_mixed_entry_products() {
    use naktam_db::lock::Object;
    use naktam_eval::{Export, Ref};
    // Manifest order is not product order. Include two different selected
    // outputs, a direct store and labels that resemble private bindings.
    let mut keys: Vec<_> = [
        "z", "a", "#input:0", "src.h", "tool", "b", "c", "d", "e", "f", "g",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();
    for src in [
        "main = pure p",
        "id : @{a : Type} -> a -> a\nid = x => x\nmain = pure (id p)",
    ] {
        keys.rotate_right(3);
        let mut p = abi::fixture(src, keys.clone()).unwrap();
        let kinds = [
            "drv", "dev", "store", "bin", "store", "drv", "out", "drv", "drv", "store", "drv",
        ];
        for (k, kind) in keys.iter().zip(kinds) {
            let obj = match kind {
                "drv" => continue,
                "store" => Object::Store("symbolic".into()),
                name => Object::Output {
                    drv: "symbolic".into(),
                    name: name.into(),
                },
            };
            p.stores.insert(k.clone(), obj.store_input().unwrap());
        }
        let v = verify(p).unwrap();
        assert_eq!(v.input_keys(), keys);
        let entry = v.entry().unwrap();
        assert!(entry.references_global("#product.Join"));
        assert!(!entry.references_global("#inputs"));
        let graph = naktam_eval::graph(&v).unwrap();
        assert!(graph.nodes.is_empty());
        assert_eq!(graph.inputs, graph.outputs);
        assert_eq!(graph.outputs.len(), keys.len());
        for (key, value) in &graph.outputs {
            let (origin, kind) = match value {
                Export::Drv(Ref::Input(k)) => (k, "drv"),
                Export::Store(k) => (k, "store"),
                Export::Selected {
                    drv: Ref::Input(k),
                    name,
                } => (k, name.as_str()),
                _ => panic!("unexpected producer"),
            };
            let slot = keys.iter().position(|k| k == origin).unwrap();
            assert_eq!(key, origin);
            assert_eq!(kinds[slot], kind);
            formal_case(format_args!(
                "mixed-input\t{}\t{}\t{key}\t{slot}\t{kind}",
                keys.join(","),
                kinds.join(",")
            ));
        }
    }
}

#[test]
fn formal_map_reads_and_replacements() {
    use naktam_eval::Ref;
    let inputs = || vec!["a".into(), "b".into(), "c".into()];
    for (imports, expression, patch, a, b) in [
        ("", "override p {}", "", 0, 1),
        ("", "override p { a = p.b }", "a:1", 1, 1),
        ("", "override p { a = p.b, b = p.a }", "a:1,b:0", 1, 0),
        (
            r#"!{ R = "Std/Record.nk" }"#,
            r#"override p (R.insert "b" p.a (R.insert "a" p.b R.empty))"#,
            "b:0,a:1",
            1,
            0,
        ),
        (
            r#"!{ K = "Std/KnownMap.nk" }"#,
            r#"K.replace "b" p.c p"#,
            "b:2",
            0,
            2,
        ),
    ] {
        let src = format!(
            r#"{imports}
main = {{
  m = {expression};
  read = (k : Text) => \{{ Just v => v; Nothing => m.c; }} m[k];
  pure {{ a = read "a", b = read "b", c = read "c", absent = read "absent", static = m.a }}
}}"#
        );
        let v = abi::verify_map(&src, inputs()).unwrap();
        let graph = naktam_eval::graph(&v).unwrap();
        assert!(graph.nodes.is_empty());
        for (field, key, expected) in [
            ("a", "a", a),
            ("b", "b", b),
            ("c", "c", 2),
            ("absent", "absent", 2),
            ("static", "a", a),
        ] {
            let actual = &graph.outputs[field];
            let input = ["a", "b", "c"]
                .into_iter()
                .position(|k| *actual == Ref::Input(k.into()))
                .unwrap();
            assert_eq!(input, expected, "{field} in {expression}");
            formal_case(format_args!("map-read\t{patch}\t{key}\t{input}"));
        }
    }
}

#[test]
fn dynamic_map_reads_evaluate_the_key_once_and_skip_the_manifest() {
    let src = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk" }
make = (name : Text) => B.allocate evidence { name = name, system = "os", builder = "x", args = [] }
manifest : Object.ProducerRef -> List Text
manifest = d => ["a", "b"]
key : Object.ProducerRef -> Text
key = d => "a"
run : Packages (manifest (make "index")) -> { default : Object.ProducerRef }
run = p => {
  updated = override p { a = p.b };
  { default = \{ Just value => value; Nothing => p.a; } updated[key (make "key")] }
}
main = pure (run p)"#;
    for (key, want) in [("a", "b"), ("missing", "a")] {
        let src = src.replace(r#"d => "a""#, &format!("d => \"{key}\""));
        let v = abi::verify_map(&src, vec!["a".into(), "b".into()]).unwrap();
        let graph = naktam_eval::graph(&v).unwrap();
        assert_eq!(graph.nodes.len(), 1);
        assert_eq!(graph.nodes[0].name, "key");
        assert_eq!(
            graph.outputs["default"],
            naktam_eval::Ref::Input(want.into())
        );
    }
}

#[test]
fn abstract_projections_use_checked_paths_and_dependent_types() {
    let src = r#"!{ R = "Std/Record.nk" }
family : Nat -> Type
family = \{ NatZero => Nat; NatSucc n => Bool; }
get : @{r : Type} -> (n : Nat) -> ?{R.Has "v" (family n) r} -> r -> family n
get = n => r => r.v
added : @{ks : List Text} -> @{r : Type} -> ?{R.Fresh "v" ks} -> R.Row ks r -> Nat
added = r => (R.insert "v" 3 r).v
ok : get 0 { v = 2 } === 2
ok = Refl
more : added {} === 3
more = Refl
main = get 0 { v = 2 } + added {}"#;
    let v = checked(src).unwrap();
    assert!(v.definitions()["get"].references_global("Std.RecordGadt.view"));
    assert!(v.definitions()["added"].references_global("#product.first"));
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "5");
    assert!(checked(&src.replace("get 0", "get 1")).is_err());
}

#[test]
fn generic_insertion_preserves_proof_and_data_fields() {
    let src = r#"!{ R = "Std/Record.nk" }
put : @{ks : List Text} -> @{r : Type} -> (key : Text) -> ?{R.Fresh key ks}
   -> R.Row ks r -> R.Row (listCons key ks) (R.Cell key Nat r)
put = key => r => R.insert key 7 r
ok : 2 === 2
ok = Refl
base = insert "proof" ok { value = 4 }
result = put "count" base
proof : 2 === 2
proof = result.proof
same : result.count === 7
same = Refl
main = result.count + result.value"#;
    let v = checked(src).unwrap();
    assert!(v.definitions()["base"].references_global("#product.Prove"));
    assert!(v.definitions()["put"].references_global("Std.RecordGadt.insertField"));
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "11");
    assert!(checked(&src.replace("put \"count\" base", "put \"value\" base")).is_err());
}

#[test]
fn inserted_fields_remain_lazy_when_selecting_a_different_output() {
    let src = r#"!{ B = "Std/Build.nk" }
make = (name : Text) => B.allocate evidence { name = name, system = "os", builder = "x", args = [] }
main = pure (insert "extra" (make "inserted") { default = make "original" })"#;
    let v = checked(src).unwrap();
    for (key, name) in [("default", "original"), ("extra", "inserted")] {
        let graph = naktam_eval::selected_graph(&v, key).unwrap();
        assert_eq!(graph.nodes.len(), 1);
        assert_eq!(graph.nodes[0].name, name);
        assert_eq!(graph.outputs[key], naktam_eval::Ref::Node(0));
    }
}

#[test]
fn overlay_checks_large_schedules_and_does_not_force_unselected_bindings() {
    let fields = (0..256)
        .map(|i| format!("key{i} = {i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let src = format!(
        "result = overlay {{ key0 = True }} {{ {fields} }}\nsame : result.key255 === 255\nsame = Refl\nmain = result.key0 + result.key255"
    );
    assert_eq!(eval(&src), "255");
    let v = checked(
        r#"!{ B = "Std/Build.nk" }
make = (name : Text) => B.allocate evidence { name = name, system = "os", builder = "x", args = [] }
main = pure (overlay { default = make "old" } { default = make "new", spare = make "unused" })"#,
    )
    .unwrap();
    let graph = naktam_eval::selected_graph(&v, "default").unwrap();
    assert_eq!(graph.nodes.len(), 1);
    assert_eq!(graph.nodes[0].name, "new");
}

#[test]
fn record_matching_follows_actual_layouts_and_preserves_arm_order() {
    let src = r#"!{ R = "Std/Record.nk" }
wide : { a : Bool, b : Nat, c : Nat, d : Nat, e : Nat, f : Nat, g : Nat, h : Nat, i : Bool, p : 1 === 1 } -> Nat
wide = \{
  { i = False, a = True, h = n, p = _ } => n;
  { a = True } => 1;
  _ => 0;
}
row = R.insert "z" True { a = 7 }
main = [wide { a = True, b = 0, c = 0, d = 0, e = 0, f = 0, g = 0, h = 8, i = False, p = Refl },
        (\{ { a, z = True } => a; _ => 0; }) row]"#;
    assert_eq!(eval(src), "[8, 7]");
    assert_eq!(
        eval(&src.replace("i = False, p = Refl", "i = True, p = Refl")),
        "[1, 7]"
    );
}

#[test]
fn record_operations_use_products_in_conversion_and_execution() {
    let src = r#"base = { a = 1, b = "text" }
more = merge base { c = 2 }
patch = { a = 4 }
updated = override more patch
result = overlay updated { b = True }
same : result === { a = 4, b = True, c = 2 }
same = Refl
main = result"#;
    let v = checked(src).unwrap();
    for name in ["more", "updated", "result"] {
        assert!(v.definitions()[name].references_global("#product.Wrap"));
    }
    assert!(v.definitions()["more"].references_global("#product.disjoint"));
    assert!(!v.definitions().keys().any(|name| name.starts_with("#row.")));
    assert!(
        !v.host_layouts()
            .keys()
            .any(|name| name.starts_with("#row.") || matches!(name.as_str(), "Schema" | "Record"))
    );
    assert_eq!(
        naktam_eval::evaluate(&v).unwrap(),
        "{ a = 4, b = True, c = 2 }"
    );
    for bad in [
        "main = merge { a = 1 } { a = 2 }",
        "patch = { a = True }\nmain = override { a = 1 } patch",
        "patch = { d = 4 }\nmain = override { a = 1 } patch",
    ] {
        assert!(checked(bad).is_err());
    }
}

#[test]
fn beta_delta_iota_zeta_and_alpha_conversion() {
    let src = r#"
Alias : Type
Alias = Nat
f : Alias -> Nat
f = x => { y = x + 1; y * 2 }
apply : @{a : Type} -> (a -> a) -> a -> a
apply = g => x => g x
p : apply f 2 === 6
p = Refl
q : ((x : Nat) => x + 0) === ((y : Nat) => y)
q = Refl
r : foldList (v => acc => v + acc) 0 [1,2,3] === 6
r = Refl
choose : Bool -> Nat
choose = \{ True => 1; False => 2; }
s : choose (3 == 4) === 2
s = Refl
main = apply f 2
"#;
    assert_eq!(eval(src), "6");
    assert!(checked(&src.replace("f 2 === 6", "f 2 === 7")).is_err());
}
#[test]
fn general_eliminators_and_structural_definitions() {
    assert_eq!(
        eval(include_str!("../../../tests/tree.nk")),
        "[15, 3, 3, 4]"
    );
    let src = r#"Vec : Type -> Nat -> Type
Vec ::= {
 Nil : @{a : Type} -> Vec a 0;
 Cons : @{a : Type} -> @{n : Nat} -> a -> Vec a n -> Vec a (n + 1);
}
xs = Cons 5 (Cons 3 Nil)
len : @{a : Type} -> @{n : Nat} -> Vec a n -> Nat
len = xs => n
count = foldVec 0 (x => acc => acc + 1) xs
p : count === 2
p = Refl
length : @{a : Type} -> @{n : Nat} -> Vec a n -> Nat
length = \{ Nil => 0; Cons x tail => 1 + length tail; }
main = [len xs, count, length xs]"#;
    assert_eq!(eval(src), "[2, 2, 2]");
}
#[test]
fn reject_bad_induction_coverage_and_escaping_locals() {
    let prefix = "Tree ::= { Leaf : Nat -> Tree; Node : Tree -> Tree -> Tree; }\nf : Tree -> Nat\n";
    for rhs in [
        r"f = \{ Leaf x => x; Node (Leaf n) _ => n; }",
        r"f = \{ Leaf x => x; Node x x => 0; }",
        r"f = \{ Leaf x => x; Node (Just n) _ => 0; _ => 1; }",
    ] {
        assert!(checked(&format!("{prefix}{rhs}")).is_err(), "{rhs}");
    }
    for src in [
        "Bad ::= { Roll : (Bad -> Nat) -> Bad; }",
        "Bad ::= { Roll : Nat -> Bool; }",
        "x : Type\nx = Type",
        "id : @{a : Type} -> a -> a\nid = x => x\nmain = id Type",
        "x : Nat\nx = evidence",
        "x : Nat\nx = Refl",
        "x : 1 > 2\nx = evidence",
        "x : 1 === 2\nx = ?",
        "main = { x = ?; 1 }",
        "main = []",
        "main = Nothing",
        "main = [Nat]",
        "main = { field = Type }",
        "main = (x => 1) evidence",
        "main = (x => x + 1) Refl",
        "x : ?{Nat} -> Nat\nx = 1",
        "main = (x => x x) (y => y)",
        "main = 10 / (2 - 2)",
        "p : Sigma Nat (n => n === 1)\np = Pair 2 Refl",
        "f : @{a : Type} -> a -> a\nf = x => 1",
        "main = { first = 1, second = first }",
    ] {
        assert!(checked(src).is_err(), "accepted: {src}");
    }
}

#[test]
fn recursion_requires_a_signature_and_structural_decrease() {
    let data = "Tree ::= { Leaf : Nat -> Tree; Node : Tree -> Tree -> Tree; }\n";
    let def = r"f = \{ Leaf x => x; Node l r => f l; }";
    let src = format!("{data}f : Tree -> Nat\n{def}\nmain = f (Node (Leaf 5) (Leaf 7))");
    assert_eq!(eval(&src), "5");
    let err = checked(&format!("{data}{def}")).unwrap_err();
    assert!(err.to_string().contains("requires a signature"), "{err}");
    for call in ["f (Node l r)", "{ l = Node l r; f l }", "{ g = f; g l }"] {
        let err = checked(&src.replace("f l;", &format!("{call};"))).unwrap_err();
        assert!(err.to_string().contains("does not decrease"), "{err}");
    }
    for src in ["x : Nat\nx = x", "f : Nat -> Nat\nf = x => f x"] {
        let err = checked(src).unwrap_err();
        assert!(err.to_string().contains("matching lambda"), "{err}");
    }
    // A signature doesn't put a sibling in scope for mutual recursion.
    let err = checked("f : Nat\ng : Nat\nf = g\ng = f").unwrap_err();
    assert!(err.to_string().contains("Unknown identifier `g`"), "{err}");
}

#[test]
fn shadowed_names_do_not_trigger_recursion() {
    let src = r"id : @{id : Type} -> id -> id
id = (x : id) => x
get : Maybe Nat -> Nat
get = \{ Nothing => 0; Just get => get; }
f = f => f
n = { local : @{n : Type} -> n -> n = (x : n) => x; n : Nat = local 2; n }
main = id (get (Just (f n)))";
    assert_eq!(eval(src), "2");
}
#[test]
fn reusable_specs_and_overrides_preserve_context() {
    let source = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", hello : Object.ProducerRef = "hello", other : Object.ProducerRef = "other", shell : Object.ProducerRef = "shell" }
main = {
       pkgs = { hello, other, shell };
       deps = override pkgs { hello = pkgs.other };
       spec = { name = "base", builder = pkgs.shell.out, system = "x86_64-linux", args = ["-c", "true"], env = { GREETER = "${deps.hello.out}/bin/hello" } };
       first = B.allocate evidence (override spec { name = "first" });
       second = B.allocate evidence (override spec { name = "second", env = { GREETER = first.out } });
       pure { default = second, first = first }
    }"#;
    let run = |s: &str| {
        verify(naktam_db::compile(
            s.into(),
            vec!["hello".into(), "other".into(), "shell".into()],
        )?)
    };
    let graph = naktam_nix::lower(&run(source).unwrap()).unwrap();
    assert_eq!(graph.nodes.len(), 2);
    assert_eq!(graph.nodes[0].name, "first");
    assert!(
        matches!(&graph.nodes[0].env["GREETER"][1],naktam_eval::Part::Output(naktam_eval::Ref::Input(n)) if n=="other")
    );
    assert!(matches!(
        &graph.nodes[1].env["GREETER"][0],
        naktam_eval::Part::Output(naktam_eval::Ref::Node(0))
    ));
    for s in [
        source.replace("hello =", "missing ="),
        source.replace("pkgs.other", "1"),
        source.replace("GREETER", "builder"),
        source.replace("first.out", "1"),
        source.replace("name = \"first\"", "newName = \"first\""),
    ] {
        assert!(run(&s).is_err(), "{s}");
    }
}

#[test]
fn shared_records_and_captured_bindings_survive_independent_updates() {
    let src = r#"
base = { name = "base", flags = ["cc"] }
rename = (name : Text) => {
  plan = override base { name = name };
  (suffix : Text) => "${plan.name}:${suffix}"
}
main = {
  a = rename "one";
  b = rename "two";
  [a "first", b "second", a "last", base.name]
}"#;
    assert_eq!(
        eval(src),
        r#"["one:first", "two:second", "one:last", "base"]"#
    );
}

#[test]
fn selected_graph_shares_bindings_and_skips_replaced_and_unrelated_recipes() {
    use naktam_eval::{Part, Ref, selected_graph};
    let program = checked(
        r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk" }
make = (label : Text) => B.allocate evidence { name = label, system = "x", builder = "x", args = [] }
unused = make "unused"
collection = (arg : Object.ProducerRef) => {
  dep = make "dep";
  left = { lib = dep, app = make "replaced" };
  right = { app = B.allocate evidence { name = "app", system = "x", builder = left.lib.out,
    args = [dep.out, left.lib.out], env = { LIB = dep.out } } };
  insert "other" (make "other") (overlay left right)
}
main = {
  pkgs = collection (make "arg");
  pure (merge pkgs { default = pkgs.app })
}
"#,
    )
    .unwrap();
    let all = naktam_eval::graph(&program).unwrap();
    assert_eq!(all.nodes.len(), 6);
    for name in ["app", "default"] {
        let graph = selected_graph(&program, name).unwrap();
        assert_eq!(graph.outputs.len(), 1);
        assert_eq!(graph.outputs[name], Ref::Node(1));
        assert_eq!(graph.nodes.len(), 2);
        assert_eq!(graph.nodes[0].name, "dep");
        let app = &graph.nodes[1];
        assert_eq!(app.name, "app");
        let dep = vec![Part::Output(Ref::Node(0))];
        assert_eq!(app.builder, dep);
        assert_eq!(app.env["LIB"], dep);
        assert_eq!(app.args, [dep.clone(), dep]);
    }
    let other = selected_graph(&program, "other").unwrap();
    assert_eq!(other.nodes.len(), 1);
    assert_eq!(other.nodes[0].name, "other");
}

#[test]
fn derived_motives_use_indices_checked_in_the_constructor_scope() {
    let src = r#"
Size : Nat -> Type
Size ::= { Mk : (n : Nat) -> Size (n / 2); }
size : @{n : Nat} -> Size n -> Nat
size = recSize (n => s => Nat) (x => x / 2)
p : size (Mk 8) === 4
p = Refl
main = size (Mk 8)
"#;
    assert_eq!(eval(src), "4");
    assert!(checked(&src.replace("n / 2", "n / 0")).is_err());
}

#[test]
fn compact_inductives_match_literals_in_conversion_and_execution() {
    let src = include_str!("../../../tests/compact.nk");
    let v = checked(src).unwrap();
    assert_eq!(
        naktam_eval::evaluate(&v).unwrap(),
        "{ answers = [6, 7, 0, 32, 12], count = [2, 1, 0], suffixes = [[2, 3], [3], []] }"
    );
    for name in ["foldNat", "foldList", "listCons"] {
        assert!(v.definitions().contains_key(name));
    }
    for name in [
        "iterNat",
        "iterList",
        "recNat",
        "recList",
        "inductNat",
        "inductList",
    ] {
        assert!(v.recursors().contains_key(name));
    }
    for bad in [
        src.replace("countdown n)", "countdown (NatSucc n))"),
        src.replace("x + sum xs", "x + sum (ListCons x xs)"),
        src.replace("NatZero => 0; ", ""),
        src.replace("ListNil => 0; ", ""),
        src.replace("pick [3, 5] === 7", "pick [3, 5] === 0"),
    ] {
        assert!(checked(&bad).is_err(), "{bad}");
    }
}

#[test]
fn formal_text_comparison() {
    for (x, y) in [
        ("", ""),
        ("", "a"),
        ("a", "ab"),
        ("ab", "a"),
        ("abc", "abd"),
        ("λ字", "λ字"),
        ("é", "e\u{301}"),
    ] {
        let want = if x == y { "True" } else { "False" };
        let src = format!(
            r#"left = "{x}"
right = "{y}"
test : (left == right) === {want}
test = Refl
main = [Just left, Nothing] == [Just right, Nothing]"#
        );
        let value = eval(&src);
        assert_eq!(value, want);
        formal_case(format_args!("text-eq\t{x}\t{y}\t{value}"));
    }
}

#[test]
fn formal_list_execution() {
    for (left, right) in [
        ("", ""),
        ("", "0"),
        ("1", ""),
        ("120", "120"),
        ("012", "021"),
        ("01", "012"),
        ("112", "1120"),
    ] {
        let list = |s: &str| {
            s.chars()
                .map(|c| c.to_string())
                .collect::<Vec<_>>()
                .join(",")
        };
        let src = format!(
            "left : List Nat\nleft = [{}]\nright : List Nat\nright = [{}]\nmain = left == right",
            list(left),
            list(right)
        );
        let value = eval(&src);
        assert_eq!(value, if left == right { "True" } else { "False" });
        formal_case(format_args!("list-eq\t{left}\t{right}\t{value}"));
    }
}

#[test]
fn formal_integer_execution() {
    for (x, y) in [(0u64, 1), (1, 3), (3, 3), (8, 3), (21, 4)] {
        let src = format!("q = divide {x}\nmain = [{x} + {y}, {x} - {y}, {x} * {y}, q {y}]");
        let values: [u64; 4] = serde_json::from_str(&eval(&src)).unwrap();
        assert_eq!(values, [x + y, x.saturating_sub(y), x * y, x / y]);
        for (op, value) in ["+", "-", "*"].into_iter().zip(values) {
            formal_case(format_args!("arith\t{op}\t{x}\t{y}\t{value}"));
        }
        formal_case(format_args!("quot\t{x}\t{y}\t{}\t{}", y - 1, values[3]));
    }
}

#[test]
fn formal_compact_and_tree_eliminators_agree_on_positions_and_order() {
    for digits in ["", "0", "1", "02", "210", "1002", "21200"] {
        let n = digits.len();
        let unary = (0..n).fold("Z".to_string(), |v, _| format!("(S {v})"));
        let chain = digits
            .chars()
            .rev()
            .fold("End".to_string(), |v, x| format!("(Link {x} {v})"));
        let xs = digits
            .chars()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ");
        let src = format!(
            r#"Unary ::= {{ Z : Unary; S : Unary -> Unary; }}
Chain ::= {{ End : Chain; Link : Nat -> Chain -> Chain; }}
size : Unary -> Nat
size = foldUnary 0 (x => x + 1)
count : Chain -> Nat
count = foldChain 0 (x => k => k + 1)
length : List Nat -> Nat
length = iterList 0 (x => k => k + 1)
ordinary = [recUnary (v => Nat) 1 (i => k => size i + 2 * k) {unary},
  foldUnary 1 (k => 2 * k) {unary},
  recChain (v => Nat) 0 (x => tail => k => x + count tail + 10 * k) {chain},
  foldChain 0 (x => k => x + 10 * k) {chain}]
compact = [recNat (v => Nat) 1 (i => k => i + 2 * k) {n},
  iterNat 1 (k => 2 * k) {n},
  recList (v => Nat) 0 (x => tail => k => x + length tail + 10 * k) [{xs}],
  iterList 0 (x => k => x + 10 * k) [{xs}]]
main = [ordinary, compact]"#
        );
        let [ordinary, compact]: [Vec<u64>; 2] = serde_json::from_str(&eval(&src)).unwrap();
        assert_eq!(ordinary, compact, "{digits}");
        formal_case(format_args!("eliminate\t{digits}\t{compact:?}"));
    }
}

#[test]
fn compact_elimination_is_stack_safe_and_proof_elimination_is_erased() {
    assert_eq!(
        eval(r"main = foldNat 0 (n => acc => acc + 1) 10000"),
        "10000"
    );
    assert_eq!(
        eval(
            "main = inductNat (n => n === n) Refl (n => ih => Refl) 1000000000000000000000000000000"
        ),
        "<erased>"
    );
    assert_eq!(
        eval(r"main = \{ NatZero => 0; NatSucc n => n; } 1000000000000000000000000000000"),
        "999999999999999999999999999999"
    );
}

#[test]
fn dependent_pairs_are_checked_library_data_at_each_sort() {
    let source = include_str!("../../../tests/pairs.nk");
    let verified = checked(source).unwrap();
    assert_eq!(
        naktam_eval::evaluate(&verified).unwrap(),
        r#"{ both = Pair <erased> <erased>, item = 9, name = "ok", number = 7, proof = <erased> }"#
    );
    assert!(verified.types.values().all(|ty| !ty.contains("#sort.")));
    assert_eq!(verified.types["positive"], "Sigma Nat (n => n > 0)");
    assert_eq!(verified.types["q"], "fst both = fst both");
    assert!(
        naktam_verify::prelude_names()
            .iter()
            .all(|n| !n.starts_with('#'))
    );
    for bad in [
        source.replace("Pair 1 (One", "Pair 2 (One"),
        source.replace("certify 7", "certify 0"),
        source.replace("Pair 1 (One 9)", "certify 1"),
        source.replace("Sigma (1 === 1) (h => Text)", "Sigma (1 === 0) (h => Text)"),
        source.replace("Sigma Nat (n => Vec n)", "Sigma Nat (n => Type)"),
    ] {
        assert!(checked(&bad).is_err(), "{bad}");
    }
}

#[test]
fn computed_environments_pass_through_with_named_outputs_and_sharing() {
    use naktam_eval::{Part, Ref};
    let src = r#"!{ B = "Std/Build.nk", R = "Std/Record.nk" }
dep = B.allocate evidence { name = "source", system = "os", builder = "cmd", args = [], outputs = ["out", "dev"] }
headers = output dep "dev"
vars = R.insert "Z" "-I${headers}/include" { A = dep.out }
spec = { name = "app", system = "os", builder = "cmd", args = ["run"], env = vars }
app = B.allocate evidence spec
main = pure { default = app, dep = dep }"#;
    let v = checked(src).unwrap();
    // A noncanonical environment needs neither conversion nor repacking.
    let ("Std.Build.allocate", [_, evidence, spec]) = v.definitions()["app"].named() else {
        panic!("{}", v.definitions()["app"])
    };
    let ("Std.Build.Adapt", [_, naktam_core::term::Term::Lam(id, _, body)]) = evidence.named()
    else {
        panic!("{evidence}")
    };
    let ("#nix.environment", [layout, _, naktam_core::term::Term::Local(arg, _)]) = body.named()
    else {
        panic!("{body}")
    };
    assert_eq!(id.id, *arg);
    assert_eq!(spec.named().0, "spec");
    assert_eq!(layout.named().0, "#product.Field");
    let graph = naktam_eval::selected_graph(&v, "default").unwrap();
    let [dep, app] = graph.nodes.as_slice() else {
        panic!()
    };
    assert_eq!(dep.outputs, ["out", "dev"]);
    assert_eq!(app.env["A"], [Part::Output(Ref::Node(0))]);
    assert_eq!(
        app.env["Z"],
        [
            Part::Literal("-I".into()),
            Part::Named {
                drv: Ref::Node(0),
                name: "dev".into()
            },
            Part::Literal("/include".into())
        ]
    );
    for key in ["__private", "outputHash", "out"] {
        let err = checked(&src.replace("\"Z\"", &format!("{key:?}")))
            .unwrap_err()
            .to_string();
        assert!(
            err.contains(&format!("reserved environment variable `{key}`")),
            "{err}"
        );
    }
    assert!(checked(&src.replace("\"-I${headers}/include\"", "7")).is_err());
}

#[test]
fn environment_policy_covers_both_branches_and_empty_products() {
    let run = |vars: &str| {
        checked(&format!(
            r#"!{{ B = "Std/Build.nk" }}
main = pure {{ default = B.allocate evidence {{ name = "x", system = "os", builder = "cmd", args = [], env = {{ {vars} }} }} }}"#
        ))
    };
    let empty = run("").unwrap();
    assert!(naktam_eval::graph(&empty).unwrap().nodes[0].env.is_empty());
    let vars = (0..32)
        .map(|i| format!("K{i:02} = \"{i}\""))
        .collect::<Vec<_>>()
        .join(", ");
    let v = run(&vars).unwrap();
    assert!(v.definitions()["main"].references_global("#product.Branch"));
    let graph = naktam_eval::graph(&v).unwrap();
    let env = &graph.nodes[0].env;
    assert_eq!(env.len(), 32);
    for i in 0..32 {
        assert_eq!(
            env[&format!("K{i:02}")],
            [naktam_eval::Part::Literal(i.to_string())]
        );
    }
    let err = run(&vars.replace("K31", "structuredAttrs"))
        .unwrap_err()
        .to_string();
    assert!(
        err.contains("reserved environment variable `structuredAttrs`"),
        "{err}"
    );
}

#[test]
fn checked_build_adapters_normalize_optional_fields_and_preserve_sharing() {
    let src = r#"!{ B = "Std/Build.nk" }
base = { name = "base", system = "os", builder = "cmd", args = ["run"] }
plain = B.allocate evidence base
fixed = B.allocate evidence (merge base { sha256 = "digest" })
vars = { FROM = plain.out, EXTRA = "ok" }
withEnv = B.allocate evidence (merge base { env = vars })
both = B.allocate evidence (merge base { env = vars, sha256 = "digest" })
multiple = B.allocate evidence (merge base { outputs = ["out", "dev"] })
multipleEnv = B.allocate evidence (merge base { env = vars, outputs = ["out", "dev"] })
main = pure { a = plain, b = fixed, c = withEnv, d = both, e = multiple, f = multipleEnv }"#;
    let v = checked(src).unwrap();
    for (name, adapter) in [
        ("plain", "#nix.plain"),
        ("fixed", "#nix.fixed"),
        ("withEnv", "#nix.environment"),
        ("both", "#nix.fixedEnvironment"),
        ("multiple", "#nix.multiple"),
        ("multipleEnv", "#nix.multipleEnvironment"),
    ] {
        assert!(v.definitions()[name].references_global(adapter));
        assert!(!v.definitions()[name].references_global("#nix.node"));
        assert!(v.definitions()[adapter].references_global("#nix.node"));
        assert!(v.definitions()[adapter].references_global("#product.first"));
    }
    // A canonical spec with no environment needs no marshalling at all.
    let ("Std.Build.allocate", [_, evidence, spec]) = v.definitions()["plain"].named() else {
        panic!()
    };
    let ("Std.Build.Adapt", [_, naktam_core::term::Term::Lam(id, _, body)]) = evidence.named()
    else {
        panic!()
    };
    let ("#nix.plain", [naktam_core::term::Term::Local(arg, _)]) = body.named() else {
        panic!()
    };
    assert_eq!(id.id, *arg);
    assert_eq!(spec.named().0, "base");
    let graph = naktam_eval::graph(&v).unwrap();
    assert_eq!(graph.nodes.len(), 6);
    for (i, d) in graph.nodes.iter().enumerate() {
        assert_eq!(d.name, "base");
        assert_eq!(d.system, "os");
        assert_eq!(d.builder, [naktam_eval::Part::Literal("cmd".into())]);
        assert_eq!(d.args, [vec![naktam_eval::Part::Literal("run".into())]]);
        assert_eq!(d.sha256.as_deref(), (i == 1 || i == 3).then_some("digest"));
        assert_eq!(
            d.outputs,
            if i >= 4 {
                vec!["out".to_owned(), "dev".to_owned()]
            } else {
                vec!["out".to_owned()]
            }
        );
        assert_eq!(d.env.is_empty(), i < 2 || i == 4);
        if i == 2 || i == 3 || i == 5 {
            assert_eq!(
                d.env["FROM"],
                [naktam_eval::Part::Output(naktam_eval::Ref::Node(0))]
            );
        }
    }
    let incompatible = r#"!{ B = "Std/Build.nk" }
base = { name = "bad", system = "os", builder = "cmd", args = ["run"] }
bad = B.allocate evidence (merge base { sha256 = "digest", outputs = ["out", "dev"] })
main = pure bad"#;
    let error = checked(incompatible).unwrap_err().to_string();
    assert!(error.contains("unexpected derivation field"), "{error}");

    for key in [
        "__internal",
        "__",
        "outputHashMode",
        "outputs",
        "passAsFile",
        "name",
        "structuredAttrs",
    ] {
        let err = checked(&src.replace("EXTRA", key)).unwrap_err().to_string();
        assert!(
            err.contains(&format!("reserved environment variable `{key}`")),
            "{err}"
        );
        assert!(!err.contains("#nix"), "{err}");
    }
    // Only the double underscore rule is a prefix ban. The other reserved
    // names must match exactly, in both directions.
    for key in ["_internal", "more__", "nameSuffix", "nam"] {
        checked(&src.replace("EXTRA", key)).unwrap();
    }
    for (input, detail) in [
        (
            src.replace(", builder = \"cmd\"", ""),
            "missing derivation field `builder`",
        ),
        (
            src.replace("args =", "oops = 0, args ="),
            "unexpected derivation field `oops`",
        ),
    ] {
        let err = checked(&input).unwrap_err().to_string();
        assert!(err.contains(detail), "{err}");
    }
    for bad in [
        src.replace("EXTRA = \"ok\"", "EXTRA = 1"),
        src.replace("env = vars", "env = True"),
        src.replace("args =", "anything ="),
    ] {
        assert!(checked(&bad).is_err(), "{bad}");
    }
}
