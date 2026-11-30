// Thin adapter for the additional ELFs. The three modules are
// provided unchanged by the pinned SQLite ELF exporter.
mod elf;
#[allow(dead_code)] // The pinned graph module also serves the finite varint sample.
mod graph;
mod inventory;

use sha2::{Digest, Sha256};
use std::fmt::Write as _;
use std::io::{self, Write as _};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const DIGEST: &str = env!("SQLITE_COMPARISON_ELF_SHA256");
const SCOPE: &str = env!("SQLITE_COMPARISON_SCOPE");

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

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args_os().collect();
    let [_, elf, graph_path, evidence_path] = args.as_slice() else {
        return Err("usage: sqlite-call-graph ELF GRAPH_JSON EVIDENCE_JSON".into());
    };
    let data = std::fs::read(elf)?;
    if format!("{:x}", Sha256::digest(&data)) != DIGEST {
        return Err("ELF SHA-256 differs from this adapter build".into());
    }
    let image = elf::Image::read(&data)?;
    let (graph, evidence) = inventory::extract(&image)?;
    let mut graph = serde_json::to_value(graph)?;
    let mut evidence = serde_json::to_value(evidence)?;
    // Replace the upstream hard-coded GCC scope. Keep its scan model unchanged.
    graph[1][0][2] = SCOPE.into();
    evidence["scope_id"] = SCOPE.into();
    for (path, value) in [(graph_path, graph), (evidence_path, evidence)] {
        let mut output = io::BufWriter::new(std::fs::File::create(path)?);
        serde_json::to_writer_pretty(&mut output, &value)?;
        output.write_all(b"\n")?;
        output.flush()?;
    }
    Ok(())
}
