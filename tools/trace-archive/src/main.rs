use clap::{Parser, Subcommand};
use miette::Result;
use trace_archive::{cas, traces};

#[derive(Parser)]
#[command(
    version,
    about = "Store content-addressed objects and archive scrubbed traces"
)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Hash, scrub, store, and retrieve content-addressed objects.
    Cas(cas::Args),
    /// Ingest, inspect, and archive agent traces.
    Traces(traces::Args),
}

fn main() -> Result<()> {
    match Cli::parse().command {
        Command::Cas(args) => cas::run(args),
        Command::Traces(args) => traces::run(args),
    }
}
