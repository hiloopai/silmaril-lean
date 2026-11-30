//! The pinned Lean toolchain as an importer step: build a checked-out source tree with `lake`
//! and export the selected declarations with the toolchain's `leanexport` (lean4export NDJSON).

use std::{
    path::{Path, PathBuf},
    process::Command,
};

use anyhow::{Context, Result, ensure};

/// The historical Lean toolchain pinned by the wiki fixture.
pub const TOOLCHAIN: &str = "leanprover/lean4:nightly-2026-10-30";

/// The toolchain's `bin` directory: `$WIKI_LEAN_BIN`, else elan's install location.
pub fn toolchain_bin() -> PathBuf {
    if let Some(dir) = std::env::var_os("WIKI_LEAN_BIN") {
        return dir.into();
    }
    let home = std::env::var_os("HOME")
        .map(PathBuf::from)
        .unwrap_or_default();
    home.join(".elan/toolchains/leanprover--lean4-nightly---nightly-2026-10-30/bin")
}

fn command(bin: &Path, program: &str, dir: &Path) -> Command {
    let mut command = Command::new(bin.join(program));
    let path = std::env::var_os("PATH").unwrap_or_default();
    let mut paths = vec![bin.to_path_buf()];
    paths.extend(std::env::split_paths(&path));
    command
        .current_dir(dir)
        .env("PATH", std::env::join_paths(paths).expect("PATH entries"))
        .env("LC_ALL", "C")
        // Keep elan from switching toolchains behind the pin.
        .env_remove("ELAN_TOOLCHAIN")
        .env("LEAN_NUM_THREADS", "4");
    command
}

/// The toolchain's self-reported identity (`lean --version`).
pub fn version(bin: &Path) -> Result<String> {
    let output = command(bin, "lean", Path::new("/"))
        .arg("--version")
        .output()
        .context("run lean")?;
    ensure!(output.status.success(), "lean --version failed");
    Ok(String::from_utf8(output.stdout)?.trim().to_owned())
}

/// `lake build` in `project`.
pub fn build(bin: &Path, project: &Path) -> Result<String> {
    let output = command(bin, "lake", project)
        .arg("build")
        .output()
        .context("run lake build")?;
    let log = String::from_utf8_lossy(&output.stdout).into_owned()
        + &String::from_utf8_lossy(&output.stderr);
    ensure!(
        output.status.success(),
        "lake build failed in {}:\n{log}",
        project.display()
    );
    Ok(log)
}

/// Export `decls` (and their transitive dependencies) from the built `modules` of `project`.
pub fn export(bin: &Path, project: &Path, modules: &[&str], decls: &[&str]) -> Result<Vec<u8>> {
    let leanexport = bin.join("leanexport");
    let output = command(bin, "lake", project)
        .arg("env")
        .arg(&leanexport)
        .args(modules)
        .arg("--")
        .args(decls)
        .output()
        .context("run leanexport")?;
    ensure!(
        output.status.success(),
        "leanexport failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    Ok(output.stdout)
}
