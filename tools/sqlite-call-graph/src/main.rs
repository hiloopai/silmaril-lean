mod elf;
mod graph;
mod inventory;
mod sample;

use serde::Serialize;
use sha2::{Digest, Sha256};
use std::fmt::Write as _;
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::Path;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const DIGEST: &str = "fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8";

fn va(address: u64) -> String {
    format!("{address:016x}")
}

fn hex(bytes: &[u8]) -> String {
    let mut result = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(result, "{byte:02x}").expect("writing to a String cannot fail");
    }
    result
}

fn sha256(bytes: &[u8]) -> String {
    hex(&Sha256::digest(bytes))
}

fn write_json(path: &Path, value: &impl Serialize) -> Result<()> {
    let mut writer = BufWriter::new(File::create(path)?);
    serde_json::to_writer_pretty(&mut writer, value)?;
    writer.write_all(b"\n")?;
    writer.flush()?;
    Ok(())
}

fn run() -> Result<()> {
    let mut args = std::env::args_os().skip(1);
    let (Some(elf), Some(output), None) = (args.next(), args.next(), args.next()) else {
        return Err(
            "usage: sqlite-call-graph <pinned libsqlite3.so> <new output directory>".into(),
        );
    };
    let data = fs::read(elf)?;
    let digest = sha256(&data);
    if digest != DIGEST {
        return Err(format!("ELF SHA-256 mismatch: expected {DIGEST}, got {digest}").into());
    }
    let image = elf::Image::read(&data)?;
    let (full, report) = inventory::extract(&image)?;
    let (sample, evidence) = sample::extract(&image)?;
    let directory = Path::new(&output);
    fs::create_dir(directory)?;
    let result = (|| {
        write_json(&directory.join("inventory.json"), &full)?;
        write_json(&directory.join("inventory-evidence.json"), &report)?;
        write_json(&directory.join("one-byte-varint.json"), &sample)?;
        write_json(&directory.join("one-byte-varint-evidence.json"), &evidence)
    })();
    if result.is_err() {
        if let Err(error) = fs::remove_dir_all(directory) {
            eprintln!("sqlite-call-graph: could not remove incomplete export: {error}");
        }
    }
    result
}

fn main() {
    if let Err(error) = run() {
        eprintln!("sqlite-call-graph: {error}");
        std::process::exit(1);
    }
}
