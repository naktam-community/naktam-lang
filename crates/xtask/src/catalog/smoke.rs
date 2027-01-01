//! Exercise installed tools and compile consumers against the actual outputs.
use super::*;
use std::{
    io::Seek,
    os::unix::fs::{MetadataExt, PermissionsExt},
};

type Packages<'a> = BTreeMap<&'a str, &'a str>;

// Use a seekable input so large binary round trips cannot fill both pipes.
fn filter(cmd: &mut Command, input: &[u8]) -> Vec<u8> {
    let mut file = tempfile::tempfile().unwrap();
    file.write_all(input).unwrap();
    file.rewind().unwrap();
    cmd.stdin(file).checked().stdout
}

fn same_file(a: &str, b: &str) {
    let id = |f| {
        let m = fs::metadata(f).unwrap();
        (m.dev(), m.ino())
    };
    assert_eq!(id(a), id(b), "{a} and {b}");
}

fn manual(root: &str, name: &str) {
    let text = cmd!("gzip", "-dc", format!("{root}/share/man/man1/{name}.1.gz")).text();
    assert!(text.contains(".SH SYNOPSIS"), "{name}");
}

fn translations(root: &str, domain: &str, count: usize) {
    let prefix = format!("{root}/share/locale");
    let catalogs = fs::read_dir(&prefix)
        .unwrap()
        .map(|d| d.unwrap().path().join(format!("LC_MESSAGES/{domain}.mo")))
        .filter(|f| f.is_file())
        .collect::<Vec<_>>();
    assert_eq!(catalogs.len(), count, "{domain}");
    for catalog in catalogs {
        cmd!("msgunfmt", catalog).checked();
    }
    let binary = fs::read(format!("{root}/bin/{domain}")).unwrap();
    assert!(binary.windows(prefix.len()).any(|w| w == prefix.as_bytes()));
    assert!(
        fs::metadata(format!("{root}/share/info/{domain}.info"))
            .unwrap()
            .len()
            > 0
    );
    manual(root, domain);
}

fn tools(p: &Packages, dir: &Path) {
    let programs = [
        ("patchelf", "patchelf"),
        ("hello", "hello"),
        ("ed", "ed"),
        ("gnused", "sed"),
        ("gnum4", "m4"),
        ("tree", "tree"),
        ("which", "which"),
        ("lzip", "lzip"),
        ("xxhash", "xxhsum"),
    ];
    let hardened = |file: &str| {
        let elf = cmd!("readelf", "-l", "-d", file).text();
        assert!(
            elf.contains("GNU_RELRO") && elf.contains("BIND_NOW"),
            "{file}"
        );
    };
    for (key, name) in programs {
        let binary = format!("{}/bin/{name}", p[key]);
        cmd!(&binary, "--version").checked();
        hardened(&binary);
    }
    for (key, file) in [
        ("bzip2", "bin/bzip2"),
        ("zlib", "lib/libz.so"),
        ("libogg", "lib/libogg.so"),
        ("libpng", "lib/libpng16.so"),
        ("libpng", "bin/pngfix"),
        ("libpng", "bin/png-fix-itxt"),
        ("libvorbis", "lib/libvorbis.so"),
        ("libvorbis", "lib/libvorbisenc.so"),
        ("libvorbis", "lib/libvorbisfile.so"),
        ("libdeflate", "bin/libdeflate-gzip"),
    ] {
        hardened(&format!("{}/{file}", p[key]));
    }
    let hello = format!("{}/bin/hello", p["hello"]);
    assert_eq!(
        Command::new(&hello).env("LC_ALL", "C").text(),
        "Hello, world!"
    );
    translations(p["hello"], "hello", 46);
    translations(p["gnused"], "sed", 42);
    translations(p["gnum4"], "m4", 27);
    for i in [1, 2] {
        assert!(
            fs::metadata(format!("{}/share/info/m4.info-{i}", p["gnum4"]))
                .unwrap()
                .len()
                > 0
        );
    }
    let mut sed = cmd!(format!("{}/bin/sed", p["gnused"]), "-E", r"s/(.)/\U\1/g");
    assert_eq!(
        filter(sed.env("LC_ALL", "C.UTF-8"), "éà\n".as_bytes()),
        "ÉÀ\n".as_bytes()
    );
    let mut m4 = Command::new(format!("{}/bin/m4", p["gnum4"]));
    assert_eq!(
        filter(&mut m4, b"esyscmd(printf hello) eval(6*7)\n"),
        b"hello 42\n"
    );
    let elf = format!("{}/bin/patchelf", p["patchelf"]);
    let copy = dir.join("hello");
    cmd!(&elf, "--set-rpath", "/unused", "--output", &copy, hello).pass();
    assert_eq!(cmd!(&elf, "--print-rpath", &copy).text(), "/unused");
    cmd!(&elf, "--shrink-rpath", &copy).pass();
    assert_eq!(cmd!(&elf, "--print-rpath", &copy).text(), "");
    let ed = Path::new(p["ed"]);
    assert_eq!(
        filter(&mut cmd!(ed.join("bin/ed"), "-s"), b"a\nhello\n.\n1p\nQ\n"),
        b"hello\n"
    );
    assert_eq!(
        ed.join("share/man/man1/red.1.gz").read_link().unwrap(),
        Path::new("ed.1.gz")
    );
    cmd!(ed.join("bin/red"), "--version").checked();
    let dirs = ["first match", "not-executable", "last"].map(|d| dir.join(d));
    for (d, mode) in dirs.iter().zip([0o755, 0o644, 0o755]) {
        fs::create_dir(d).unwrap();
        write(d.join("probe"), []);
        fs::set_permissions(d.join("probe"), fs::Permissions::from_mode(mode)).unwrap();
    }
    let found = cmd!(format!("{}/bin/which", p["which"]), "--all", "probe")
        .env("PATH", env::join_paths(&dirs).unwrap())
        .checked();
    assert_eq!(
        found.stdout,
        format!("{}/probe\n{}/probe\n", dirs[0].display(), dirs[2].display()).as_bytes()
    );
    for name in ["which", "lzip", "ed"] {
        let root = Path::new(p[name]);
        assert!(root.join(format!("share/info/{name}.info")).is_file());
        assert!(root.join(format!("share/man/man1/{name}.1.gz")).is_file());
    }
    manual(p["tree"], "tree");
}

fn compression(p: &Packages, dir: &Path) {
    let bz = format!("{}/bin/bzip2", p["bzip2"]);
    let payload = b"naktam\0bzip2 test\n".repeat(8192);
    for (encoder, decoder) in [(bz.as_str(), "bzip2"), ("bzip2", bz.as_str())] {
        let compressed = filter(&mut cmd!(encoder, "-c"), &payload);
        assert_eq!(filter(&mut cmd!(decoder, "-dc"), &compressed), payload);
    }
    let lzip = format!("{}/bin/lzip", p["lzip"]);
    let input = b"naktam\0lzip test\n";
    let compressed = filter(&mut cmd!(&lzip, "-c"), input);
    assert_eq!(filter(&mut cmd!(&lzip, "-dc"), &compressed), input);
    let gzip = format!("{}/bin/libdeflate-gzip", p["libdeflate"]);
    let gunzip = format!("{}/bin/libdeflate-gunzip", p["libdeflate"]);
    cmd!(&gzip, "-V").checked();
    same_file(&gzip, &gunzip);
    let bytes = (0..=255u8).collect::<Vec<_>>().repeat(32);
    let sample = dir.join("sample");
    write(&sample, &bytes);
    cmd!(gzip, &sample).pass();
    assert!(!sample.exists());
    let compressed = dir.join("sample.gz");
    assert_eq!(cmd!("gzip", "-dc", &compressed).checked().stdout, bytes);
    cmd!(gunzip, compressed).pass();
    assert_eq!(fs::read(sample).unwrap(), bytes);
    let refs = cmd!("nix-store", "-q", "--references", p["libdeflate"]).text();
    assert!(!refs.contains(p["zlib"]));
}

fn libraries(p: &Packages) {
    let (ogg, png, vorbis, z) = (p["libogg"], p["libpng"], p["libvorbis"], p["zlib"]);
    assert!(!Path::new(ogg).join("lib/libogg.a").exists());
    same_file(
        &format!("{ogg}/lib/libogg.so.0"),
        &format!("{ogg}/lib/libogg.so"),
    );
    let metadata = read(format!("{ogg}/lib/pkgconfig/ogg.pc"));
    assert!(metadata.lines().any(|l| l == format!("prefix={ogg}")));
    for file in ["index.html", "libogg/index.html", "rfc3533.txt"] {
        assert!(
            Path::new(ogg)
                .join("share/doc/ogg/html")
                .join(file)
                .is_file()
        );
    }
    for (root, stem, version, dep, pc) in [
        (png, "png16", 16, z, "libpng16"),
        (vorbis, "vorbis", 0, ogg, "vorbis"),
        (vorbis, "vorbisenc", 2, vorbis, "vorbisenc"),
        (vorbis, "vorbisfile", 3, vorbis, "vorbisfile"),
    ] {
        let soname = format!("lib{stem}.so.{version}");
        let elf = cmd!("readelf", "-d", format!("{root}/lib/lib{stem}.so")).text();
        assert!(elf.contains(&format!("[{soname}]")) && elf.contains(&format!("{dep}/lib")));
        let metadata = read(format!("{root}/lib/pkgconfig/{pc}.pc"));
        assert!(
            metadata.contains(&format!("prefix={root}"))
                && metadata.contains(&format!("-l{stem}"))
                && !metadata.contains('@')
        );
        let archive = read(format!("{root}/lib/lib{stem}.la"));
        assert!(
            archive.contains(&format!("dlname='{soname}'"))
                && archive.contains("dependency_libs=''")
        );
    }
    assert_eq!(
        cmd!(format!("{png}/bin/libpng-config"), "--prefix").text(),
        png
    );
    assert!(
        cmd!("readelf", "-V", format!("{png}/lib/libpng.so"))
            .text()
            .contains("PNG16_0")
    );
    let version = z.rsplit_once("-zlib-").unwrap().1;
    for alias in ["libz.so", "libz.so.1"] {
        assert_eq!(
            fs::read_link(format!("{z}/lib/{alias}")).unwrap(),
            PathBuf::from(format!("libz.so.{version}"))
        );
    }
    for file in [
        "lib/libz.a",
        "include/zlib.h",
        "include/zconf.h",
        "share/man/man3/zlib.3.gz",
    ] {
        assert!(Path::new(z).join(file).is_file());
    }
    let metadata = read(format!("{z}/share/pkgconfig/zlib.pc"));
    for line in [
        format!("prefix={z}"),
        format!("Version: {version}"),
        "Libs: -lz".into(),
    ] {
        assert!(metadata.lines().any(|l| l == line));
    }
    for (root, name) in [(png, "png"), (ogg, "ogg"), (vorbis, "vorbis"), (z, "z")] {
        assert!(Path::new(root).join(format!("lib/lib{name}.so")).is_file());
    }
    for (root, dep) in [(png, z), (vorbis, ogg)] {
        assert!(
            read(format!("{root}/nix-support/propagated-build-inputs"))
                .split_whitespace()
                .any(|s| s == dep)
        );
    }
}

pub fn run(p: &Packages, dir: &Path, fixtures: &Path, cmake: Option<&Path>) {
    tools(p, dir);
    compression(p, dir);
    libraries(p);
    let mut cc = cmd!("cc", fixtures.join("client.c"), "-o", "client");
    for root in [p["libpng"], p["libvorbis"], p["zlib"], p["libogg"]] {
        cc.args([
            format!("-I{root}/include"),
            format!("-L{root}/lib"),
            format!("-Wl,-rpath,{root}/lib"),
        ]);
    }
    cc.args([
        "-lpng",
        "-lvorbisenc",
        "-lvorbisfile",
        "-lvorbis",
        "-lz",
        "-logg",
    ])
    .current_dir(dir)
    .pass();
    Command::new(dir.join("client")).current_dir(dir).pass();
    if let Some(cmake) = cmake {
        // Ninja spawns `sh` for its generated commands. Supply the catalog's
        // pinned tool only to the CMake consumer, not the rest of the suite.
        let path = env::var_os("PATH").unwrap();
        let bins = std::iter::once(bootstrap_shell().join("bin")).chain(env::split_paths(&path));
        let path = env::join_paths(bins).unwrap();
        let ogg = p["libogg"];
        let version = ogg.rsplit_once("-libogg-").unwrap().1;
        cmd!(
            cmake,
            "-S",
            fixtures,
            "-B",
            "build",
            "-G",
            "Ninja",
            format!("-DPREFIX={ogg}"),
            format!("-DEXPECTED={version}"),
            format!("-DXXHASH={}", p["xxhash"]),
            format!("-DDEFLATE={}", p["libdeflate"])
        )
        .env("PATH", &path)
        .current_dir(dir)
        .pass();
        cmd!(cmake, "--build", "build")
            .env("PATH", path)
            .current_dir(dir)
            .pass();
        for binary in ["consumer_static", "consumer_shared"] {
            Command::new(dir.join("build").join(binary))
                .current_dir(dir)
                .pass();
        }
    }
}
