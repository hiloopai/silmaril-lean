//! `wiki-fixture --fixture DIR --work DIR --out DIR --wasm-v1 F --wasm-successor F --wasm-malicious F`
//! runs the P10 scenario and prints its evidence summary.

use std::path::PathBuf;

use anyhow::{Context, Result, bail};
use wiki_cli::{lean, scenario};

fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let value = |flag: &str, args: &mut dyn Iterator<Item = String>| -> Result<PathBuf> {
        Ok(PathBuf::from(
            args.next()
                .with_context(|| format!("{flag} needs a value"))?,
        ))
    };
    let (mut fixture, mut work, mut out, mut v1, mut successor, mut malicious) =
        (None, None, None, None, None, None);
    let mut lean_bin = lean::toolchain_bin();
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--fixture" => fixture = Some(value(&flag, &mut args)?),
            "--work" => work = Some(value(&flag, &mut args)?),
            "--out" => out = Some(value(&flag, &mut args)?),
            "--wasm-v1" => v1 = Some(value(&flag, &mut args)?),
            "--wasm-successor" => successor = Some(value(&flag, &mut args)?),
            "--wasm-malicious" => malicious = Some(value(&flag, &mut args)?),
            "--lean-bin" => lean_bin = value(&flag, &mut args)?,
            other => bail!("unknown argument {other}"),
        }
    }
    let inputs = scenario::Inputs {
        fixture: fixture.context("--fixture")?,
        work: work.context("--work")?,
        out: out.context("--out")?,
        wasm_v1: v1.context("--wasm-v1")?,
        wasm_successor: successor.context("--wasm-successor")?,
        wasm_malicious: malicious.context("--wasm-malicious")?,
        lean_bin,
    };
    let evidence = scenario::run(&inputs)?;
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "identity": evidence["identity"],
            "admissions": evidence["admissions"],
            "snapshots": evidence["snapshots"],
            "checkers": evidence["checkers"],
            "dependencySensitiveReplay": evidence["dependencySensitiveReplay"],
            "blocksWritten": evidence["blocksWritten"],
        }))?
    );
    Ok(())
}
