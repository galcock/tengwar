fn main() {
    println!("cargo:rerun-if-changed=src/shim.c");
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo::rustc-check-cfg=cfg(native)");
    let get = |k: &str| std::env::var(k).unwrap_or_default();
    // Everywhere else programs run in the reference engine.
    if get("CARGO_CFG_TARGET_FAMILY") == "unix" && ["x86_64", "aarch64"].contains(&get("CARGO_CFG_TARGET_ARCH").as_str()) {
        println!("cargo::rustc-cfg=native");
        cc::Build::new().file("src/shim.c").opt_level(2).compile("twshim");
    }
}
