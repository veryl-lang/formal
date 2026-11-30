use std::{env, fs, path::PathBuf};

fn main() {
    // The nightly candidate and the pinned revision can expose different IR types.
    let ir = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap())
        .join("../../../veryl/crates/simulator/src/ir.rs");
    println!("cargo:rerun-if-changed={}", ir.display());
    println!("cargo:rustc-check-cfg=cfg(veryl_cell_space)");
    let source = fs::read_to_string(ir).expect("read Veryl simulator IR");
    if source
        .lines()
        .any(|line| line.contains("pub dataflow:") && line.contains("::CellSpace"))
    {
        println!("cargo:rustc-cfg=veryl_cell_space");
    }
}
