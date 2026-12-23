// Worker argv: one hex-encoded UTF-8 argument per plain parameter, followed
// by immutable paths. Only the latter carry typed dependency edges and are
// subject to Nix path rewriting. No file is opened in the generator.
fn worker(slot: u64, labels: V, sources: V) -> V {
    Job(Rc::new(move || {
        if let Some(drv) = replayed() {
            return Object(drv.select("out".into()));
        }
        let builder = var(&format!("naktamWorker{slot}"));
        let mut inputs = Inputs::default();
        inputs.srcs.insert(base(&builder));
        let mut args: Vec<String> = items(&labels)
            .iter()
            .map(|x| plain(x).bytes().map(|b| format!("{b:02x}")).collect())
            .collect();
        let vars = BTreeMap::from([("naktamLabels".into(), args.len().to_string())]);
        for source in items(&sources).iter() {
            args.push(inputs.string(&render(source.clone())));
        }
        let drv = inputs.add(
            "naktam-bytes-v1".into(),
            "x86_64-linux".into(),
            builder,
            args,
            vars,
            vec!["out".into()],
            None,
            true,
        );
        Object(drv.select("out".into()))
    }))
}

fn run_worker() {
    let n: usize = var("naktamLabels").parse().unwrap();
    let mut args = env::args().skip(1);
    let labels = list(
        (0..n)
            .map(|_| {
                let arg = args.next().expect("missing worker label");
                let data = (0..arg.len())
                    .step_by(2)
                    .map(|i| u8::from_str_radix(&arg[i..i + 2], 16).unwrap())
                    .collect();
                Text(String::from_utf8(data).unwrap(), vec![])
            })
            .collect(),
    );
    let sources = list(
        args.map(|path| {
            Object(Artifact {
                path,
                ready: true,
                drv: String::new(),
                selected: String::new(),
                outputs: BTreeMap::new(),
            })
        })
        .collect(),
    );
    let job = apply(apply(invoke(0, &Env::new()), labels), sources);
    fs::write(var("out"), data(&run(&job), true)).unwrap();
}
