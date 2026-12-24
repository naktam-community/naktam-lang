// A compiler-selected layout describes each argument. Plain data is framed
// separately from contextual strings, keeping every placeholder visible to Nix.
#[derive(Clone)]
enum Shape {
    Text,
    Nat,
    Bool,
    Store,
    List(Box<Shape>),
    Row(Vec<(String, Shape)>),
}
fn take_bytes<'a>(data: &mut &'a [u8], n: usize) -> &'a [u8] {
    let (head, tail) = data.split_at(n);
    *data = tail;
    head
}
fn count(data: &mut &[u8]) -> usize {
    u32::from_le_bytes(take_bytes(data, 4).try_into().unwrap()) as usize
}
fn put_count(out: &mut Vec<u8>, n: usize) {
    out.extend_from_slice(&u32::try_from(n).unwrap().to_le_bytes());
}
fn put_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    put_count(out, bytes.len());
    out.extend_from_slice(bytes);
}
fn get_bytes<'a>(data: &mut &'a [u8]) -> &'a [u8] {
    let n = count(data);
    take_bytes(data, n)
}
fn shape(data: &mut &[u8]) -> Shape {
    match take_bytes(data, 1)[0] {
        b't' => Shape::Text,
        b'n' => Shape::Nat,
        b'b' => Shape::Bool,
        b's' => Shape::Store,
        b'l' => Shape::List(Box::new(shape(data))),
        b'r' => Shape::Row(
            (0..count(data))
                .map(|_| {
                    let key = String::from_utf8(get_bytes(data).to_vec()).unwrap();
                    (key, shape(data))
                })
                .collect(),
        ),
        _ => panic!("invalid capture layout"),
    }
}
fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8] = b"0123456789abcdef";
    let mut encoded = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        encoded.push(DIGITS[(b >> 4) as usize] as char);
        encoded.push(DIGITS[(b & 15) as usize] as char);
    }
    encoded
}
fn unhex(arg: &str) -> Vec<u8> {
    assert_eq!(arg.len() % 2, 0);
    (0..arg.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&arg[i..i + 2], 16).unwrap())
        .collect()
}
fn pack(s: &Shape, v: &V, data: &mut Vec<u8>, paths: &mut Vec<String>, inputs: &mut Inputs) {
    match s {
        Shape::Text => {
            let Text(value, refs) = force(v) else {
                panic!("expected captured Text")
            };
            put_count(data, refs.len());
            for a in &refs {
                put_count(data, paths.len());
                paths.push(inputs.string(&render(Object(a.clone()))));
            }
            if refs.is_empty() {
                put_bytes(data, value.as_bytes());
            } else {
                let parts: Vec<_> = value.split('\0').collect();
                put_count(data, parts.len());
                for part in parts {
                    put_count(data, paths.len());
                    paths.push(inputs.string(&Text(part.into(), refs.clone())));
                }
            }
        }
        Shape::Nat => put_bytes(data, &nat(v).digits()),
        Shape::Bool => data.push(match force(v) {
            Tag("True", _) => 1,
            Tag("False", _) => 0,
            _ => panic!("expected captured Bool"),
        }),
        Shape::Store => {
            put_count(data, paths.len());
            paths.push(inputs.string(&render(v.clone())));
        }
        Shape::List(element) => {
            let xs = items(v);
            put_count(data, xs.len());
            for x in xs.iter() {
                pack(element, x, data, paths, inputs);
            }
        }
        Shape::Row(fields) => {
            let row = row_fields(&force(v));
            for (key, s) in fields {
                pack(s, &row[key], data, paths, inputs);
            }
        }
    }
}
fn ready(path: String) -> Artifact {
    Artifact {
        path,
        ready: true,
        drv: String::new(),
        selected: String::new(),
        outputs: BTreeMap::new(),
    }
}
fn unpack(s: &Shape, data: &mut &[u8], paths: &[String]) -> V {
    match s {
        Shape::Text => {
            let refs: Vec<_> = (0..count(data))
                .map(|_| ready(paths[count(data)].clone()))
                .collect();
            let value = if refs.is_empty() {
                String::from_utf8(get_bytes(data).to_vec()).unwrap()
            } else {
                (0..count(data))
                    .map(|_| paths[count(data)].clone())
                    .collect::<Vec<_>>()
                    .join("\0")
            };
            Text(value, refs)
        }
        Shape::Nat => Number(Natural::canonical(get_bytes(data).to_vec())),
        Shape::Bool => boolean(take_bytes(data, 1)[0] != 0),
        Shape::Store => Object(ready(paths[count(data)].clone())),
        Shape::List(element) => list(
            (0..count(data))
                .map(|_| unpack(element, data, paths))
                .collect(),
        ),
        Shape::Row(fields) => {
            let mut tail = Tag("#product.Nil", vec![]);
            let values: Vec<_> = fields
                .iter()
                .map(|(key, s)| (key, unpack(s, data, paths)))
                .collect();
            for (key, value) in values.into_iter().rev() {
                tail = Tag(
                    "#product.Cons",
                    vec![
                        Hidden(Rc::new(text(key))),
                        Hidden(Rc::new(Unit)),
                        Hidden(Rc::new(Unit)),
                        value,
                        tail,
                    ],
                );
            }
            Tag(
                "#product.Wrap",
                vec![Hidden(Rc::new(Unit)), Hidden(Rc::new(Unit)), tail],
            )
        }
    }
}
fn inferred_worker(slot: u64, shapes: Vec<u8>, captures: Vec<V>) -> V {
    function(move |_| {
        let shapes = shapes.clone();
        let captures = captures.clone();
        Job(Rc::new(move || {
            if let Some(drv) = replayed() {
                return Object(drv.select("out".into()));
            }
            let builder = var(&format!("naktamWorker{slot}"));
            let mut inputs = Inputs::default();
            inputs.srcs.insert(base(&builder));
            let mut layout = shapes.as_slice();
            let mut data = vec![];
            let mut paths = vec![];
            for value in &captures {
                pack(
                    &shape(&mut layout),
                    value,
                    &mut data,
                    &mut paths,
                    &mut inputs,
                );
            }
            assert!(layout.is_empty());
            let mut args = vec![hex(&data)];
            args.extend(paths);
            let vars = BTreeMap::from([("naktamCaptureShape".into(), hex(&shapes))]);
            Object(
                inputs
                    .add(
                        "naktam-bytes-v1".into(),
                        "x86_64-linux".into(),
                        builder,
                        args,
                        vars,
                        vec!["out".into()],
                        None,
                        true,
                    )
                    .select("out".into()),
            )
        }))
    })
}
fn run_inferred_worker() {
    let shapes = unhex(&var("naktamCaptureShape"));
    let mut layout = shapes.as_slice();
    let mut args = env::args().skip(1);
    let payload = unhex(&args.next().expect("missing captured data"));
    let mut data = payload.as_slice();
    let paths = args.collect::<Vec<_>>();
    let mut e = Env::new();
    while !layout.is_empty() {
        e.insert(
            e.len() as u32,
            unpack(&shape(&mut layout), &mut data, &paths),
        );
    }
    assert!(data.is_empty());
    fs::write(var("out"), self::data(&run(&invoke(0, &e)), true)).unwrap();
}
