//! Embeds the pages in desktop/dist (made by scripts/assemble.py), compressed.
use flate2::{write::DeflateEncoder, Compression};
use std::{env, fs, io::Write, path::{Path, PathBuf}};

fn walk(dir: &Path, files: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap_or_else(|e| panic!("{}: {e}; run scripts/assemble.py first", dir.display())) {
        let path = entry.unwrap().path();
        if path.is_dir() { walk(&path, files) } else { files.push(path) }
    }
}

fn main() {
    let root = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let (dist, out) = (root.join("dist"), PathBuf::from(env::var("OUT_DIR").unwrap()));
    println!("cargo:rerun-if-changed=dist");
    println!("cargo:rerun-if-changed=icon.ico");
    println!("cargo:rerun-if-changed=app.manifest");
    println!("cargo:rerun-if-changed=../recurrence/ids.json");
    let mut files = vec![];
    walk(&dist, &mut files);
    files.sort();
    let mut table = String::from("pub static FILES: &[(&str, &[u8])] = &[\n");
    for (i, file) in files.iter().enumerate() {
        let mut encoder = DeflateEncoder::new(vec![], Compression::best());
        encoder.write_all(&fs::read(file).unwrap()).unwrap();
        fs::write(out.join(format!("{i}.z")), encoder.finish().unwrap()).unwrap();
        let name = file.strip_prefix(&dist).unwrap().to_str().unwrap().replace('\\', "/");
        table.push_str(&format!("({name:?}, include_bytes!(concat!(env!(\"OUT_DIR\"), \"/{i}.z\"))),\n"));
    }
    table.push_str("];\n");
    fs::write(out.join("files.rs"), table).unwrap();
    if env::var("CARGO_CFG_WINDOWS").is_ok() {
        winresource::WindowsResource::new()
            .set_icon("icon.ico")
            .set_manifest_file("app.manifest")
            .set("ProductName", "数学演習ラボ")
            .set("FileDescription", "数学演習ラボ")
            .compile()
            .unwrap();
    }
}
