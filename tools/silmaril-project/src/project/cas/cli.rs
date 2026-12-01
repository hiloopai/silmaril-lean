use std::path::PathBuf;

use clap::Subcommand;
use miette::{IntoDiagnostic, Result};

use super::{
    pack,
    schema::{INDEXES, Link},
    store, verify,
};

#[derive(Subcommand)]
pub enum Command {
    /// Pack an authored project and its locked artifacts without running Lean
    Pack {
        /// Project directory
        #[arg(long, default_value = ".")]
        dir: PathBuf,
        /// Block store (dir:, redb:, car:, hosted:, or public:)
        #[arg(long)]
        store: String,
        /// Largest blob size stored raw, in bytes
        #[arg(long, default_value_t = 8 * 1024 * 1024)]
        xorb_threshold: usize,
        /// Lean dump path relative to the project
        #[arg(long)]
        dump: Option<PathBuf>,
        /// Parent project snapshot CID, already in the store
        #[arg(long)]
        parent: Option<Link>,
        /// Frozen silmaril.trust-core.v1 export
        #[arg(long)]
        trust: Option<PathBuf>,
        /// Reject trust violations and incomplete evidence
        #[arg(long, requires = "trust")]
        strict_trust: bool,
        /// Canonical external judgment block, as KIND=CID=PATH
        #[arg(long = "judgment")]
        judgments: Vec<String>,
    },
    /// Upload a verified closure, then optionally update a Hosted CAS collection ref
    Publish {
        /// Project snapshot DRISL CID
        snapshot: Link,
        /// Block store (dir:, redb:, car:, hosted:, or public:)
        #[arg(long)]
        store: String,
        /// Hosted data endpoint, including /namespaces/<collection> when needed
        #[arg(long)]
        endpoint: String,
        /// Upload the closure as a single CARv2 to the Hosted CAS root endpoint
        #[arg(long)]
        car_transport: bool,
        /// Also send logical Xorb blobs to the given Hosted CAS root URL
        #[arg(long)]
        xorb_endpoint: Option<String>,
        /// Complete control URL ending in /<collection>/refs/<ref>
        #[arg(long)]
        ref_url: Option<String>,
        /// Expected ref revision. Omit for create-only
        #[arg(long, requires = "ref_url")]
        revision: Option<String>,
    },
    /// Check and copy a snapshot closure to another local store
    Fetch {
        /// Project snapshot DRISL CID
        #[arg(required_unless_present = "ref_url")]
        snapshot: Option<Link>,
        /// Resolve a Hosted CAS collection ref to a snapshot CID
        #[arg(long, conflicts_with = "snapshot")]
        ref_url: Option<String>,
        /// Block store (dir:, redb:, car:, hosted:, or public:)
        #[arg(long)]
        store: String,
        /// Destination block store
        #[arg(long)]
        to: String,
        /// Download CARv2 using a hosted: root store
        #[arg(long)]
        car_transport: bool,
    },
    /// Restore captured source, artifacts and projection into a fresh directory
    Materialize {
        /// Project snapshot DRISL CID
        snapshot: Link,
        /// Block store (dir:, redb:, car:, hosted:, or public:)
        #[arg(long)]
        store: String,
        /// Fresh directory to create
        #[arg(long)]
        out: PathBuf,
    },
    /// Verify a project snapshot and its linked blocks
    Verify {
        /// Project snapshot DRISL CID
        snapshot: Link,
        /// Block store (dir:, redb:, car:, hosted:, or public:)
        #[arg(long)]
        store: String,
    },
    /// Compare the indexes of two snapshots in a store
    Diff {
        /// Base snapshot DRISL CID
        before: Link,
        /// Successor snapshot DRISL CID
        after: Link,
        /// Block store (dir:, redb:, car:, hosted:, or public:)
        #[arg(long)]
        store: String,
    },
    /// Query the read-only project SQLite projection
    SqliteQuery {
        /// Project snapshot DRISL CID
        snapshot: Link,
        /// Block store (dir:, redb:, car:, hosted:, or public:)
        #[arg(long)]
        store: String,
        /// Verify SQLite reads against the linked range manifest
        #[arg(long)]
        verified_ranges: bool,
        /// Read Xorb-backed SQLite through this Hosted CAS root URL
        #[arg(long)]
        xorb_endpoint: Option<String>,
        /// SQL statement to run in the read-only database
        #[arg(long, conflicts_with = "view")]
        sql: Option<String>,
        /// Named query to run (default: summary)
        #[arg(long, value_parser = ["summary", "errors", "gaps", "findings", "deprecated"])]
        view: Option<String>,
    },
    /// Display the snapshot record and its native links
    Inspect {
        /// Project snapshot DRISL CID
        snapshot: Link,
        /// Block store (dir:, redb:, car:, hosted:, or public:)
        #[arg(long)]
        store: String,
        /// Galadriel base URL for the deep link
        #[arg(long)]
        galadriel_url: Option<String>,
        /// Public block store base URL for inspect links
        #[arg(long)]
        cas_url: Option<String>,
    },
}

pub fn run(command: Command) -> Result<()> {
    match command {
        Command::Pack {
            dir,
            store: spec,
            xorb_threshold,
            dump,
            parent,
            trust,
            strict_trust,
            judgments,
        } => {
            let cas = store::open(&spec, parent.is_some())?;
            let trust = trust
                .as_deref()
                .map(|path| {
                    super::trust::pack(cas.clone(), &dir, path, strict_trust, xorb_threshold)
                })
                .transpose()?;
            let judgments = judgments
                .iter()
                .map(|spec| {
                    let mut parts = spec.splitn(3, '=');
                    let kind = parts.next().filter(|k| !k.is_empty());
                    let cid = parts.next();
                    let path = parts.next();
                    let (Some(kind), Some(cid), Some(path)) = (kind, cid, path) else {
                        miette::bail!("expected judgment KIND=CID=PATH");
                    };
                    let cid: Link = cid.parse().into_diagnostic()?;
                    let bytes = std::fs::read(path).into_diagnostic()?;
                    super::schema::decode(cid, &bytes)?;
                    covalence_cas_trait::Put::put(cas.as_ref(), bytes.into()).into_diagnostic()?;
                    Ok(super::schema::map([
                        ("kind", super::schema::string(kind)),
                        ("cid", covalence_lib_dasl::Value::Link(cid)),
                    ]))
                })
                .collect::<Result<Vec<_>>>()?;
            let snapshot = pack::run(
                cas.clone(),
                &dir,
                xorb_threshold,
                dump.as_deref(),
                parent,
                trust,
                judgments,
            )?;
            verify::closure(cas.clone(), snapshot, None)?;
            store::finish(&spec, cas.as_ref(), snapshot)?;
            println!("{snapshot}");
        }
        Command::Publish {
            snapshot,
            store: spec,
            endpoint,
            car_transport,
            xorb_endpoint,
            ref_url,
            revision,
        } => {
            let source = store::open(&spec, true)?;
            let destination = super::http::open(&endpoint, true)?;
            let report = if car_transport {
                let stats = verify::closure(source.clone(), snapshot, None)?;
                super::http::upload_car(&endpoint, source.as_ref(), snapshot)?;
                stats
            } else {
                verify::closure(source.clone(), snapshot, Some(destination.as_ref()))?
            };
            if let Some(endpoint) = xorb_endpoint {
                for manifest in report.xorbs {
                    super::http::upload_xorb(&endpoint, source.as_ref(), manifest)?;
                }
            }
            if let Some(url) = ref_url {
                let collection = super::http::collection_blocks(&url)?;
                verify::closure(collection, snapshot, None)?;
                super::http::write_ref(&url, snapshot, revision.as_deref())?;
            }
            println!("{snapshot} {} blocks {} bytes", report.blocks, report.bytes);
        }
        Command::Fetch {
            snapshot,
            ref_url,
            store: source,
            to,
            car_transport,
        } => {
            let snapshot = match snapshot {
                Some(snapshot) => snapshot,
                None => super::http::read_ref(
                    ref_url
                        .as_deref()
                        .ok_or_else(|| miette::miette!("missing snapshot or ref"))?,
                )?,
            };
            let source = if car_transport {
                let endpoint = source
                    .strip_prefix("hosted:")
                    .ok_or_else(|| miette::miette!("CAR download requires a hosted: store"))?;
                super::http::download_car(endpoint, snapshot)?
            } else {
                store::open(&source, true)?
            };
            let destination = store::open(&to, false)?;
            let report = verify::closure(source, snapshot, Some(destination.as_ref()))?;
            store::finish(&to, destination.as_ref(), snapshot)?;
            println!("{snapshot} {} blocks {} bytes", report.blocks, report.bytes);
        }
        Command::Materialize {
            snapshot,
            store: spec,
            out,
        } => {
            super::materialize::run(store::open(&spec, true)?, snapshot, &out)?;
        }
        Command::Verify {
            snapshot,
            store: spec,
        } => {
            let cas = store::open(&spec, true)?;
            let report = verify::closure(cas, snapshot, None)?;
            println!("{snapshot} {} blocks {} bytes", report.blocks, report.bytes);
        }
        Command::Diff {
            before,
            after,
            store: spec,
        } => {
            let cas = store::open(&spec, true)?;
            let before = verify::snapshot(cas.as_ref(), before)?;
            let after = verify::snapshot(cas.as_ref(), after)?;
            for name in INDEXES {
                let before = verify::index(&before, name, cas.clone())?;
                let after = verify::index(&after, name, cas.clone())?;
                for change in before.diff_iter(&after).into_diagnostic()? {
                    let change = change.into_diagnostic()?;
                    let key = std::str::from_utf8(&change.key).into_diagnostic()?;
                    let action = match (change.old, change.new) {
                        (None, _) => "added",
                        (_, None) => "removed",
                        _ => "changed",
                    };
                    println!("{name} {action} {key}");
                }
            }
        }
        Command::SqliteQuery {
            snapshot,
            store: spec,
            verified_ranges,
            xorb_endpoint,
            sql,
            view,
        } => {
            let cas = store::open(&spec, true)?;
            let sql = sql.as_deref().unwrap_or(match view.as_deref() {
                Some("errors") => {
                    "SELECT * FROM findings WHERE classification = 'error' ORDER BY problem"
                }
                Some("gaps") => {
                    "SELECT * FROM findings WHERE classification = 'model_gap' ORDER BY problem"
                }
                Some("findings") => "SELECT * FROM findings ORDER BY problem",
                Some("deprecated") => "SELECT * FROM deprecated_problems ORDER BY problem",
                _ => "SELECT * FROM summary ORDER BY problem",
            });
            super::sqlite::query(
                cas,
                snapshot,
                verified_ranges,
                sql,
                xorb_endpoint.as_deref(),
            )?;
        }
        Command::Inspect {
            snapshot,
            store: spec,
            galadriel_url,
            cas_url,
        } => {
            let cas = store::open(&spec, true)?;
            let value = verify::snapshot(cas.as_ref(), snapshot)?;
            println!("{value:#?}");
            let cas_url = cas_url.as_deref().or_else(|| spec.strip_prefix("public:"));
            if let Some(cas_url) = cas_url {
                if let Some(galadriel) = galadriel_url {
                    let encoded: String = cas_url
                        .bytes()
                        .map(|b| {
                            if b.is_ascii_alphanumeric() || b"-._~".contains(&b) {
                                char::from(b).to_string()
                            } else {
                                format!("%{b:02X}")
                            }
                        })
                        .collect();
                    println!("{galadriel}?cas={snapshot}&casUrl={encoded}");
                }
                if let Some(projection) = verify::fields(&value)?.get("projection") {
                    let projection = store::record(cas.as_ref(), super::schema::link(projection)?)?;
                    let sqlite = verify::field(&projection, "sqlite")?;
                    if let Some(blob) = verify::fields(sqlite)?.get("blob") {
                        let raw = super::schema::link(blob)?
                            .raw_blake3()
                            .ok_or_else(|| miette::miette!("expected raw BLAKE3 CID"))?;
                        println!(
                            "project.sqlite {}/{}",
                            cas_url.trim_end_matches('/'),
                            store::digest_path(&raw)
                        );
                    }
                }
            }
        }
    }
    Ok(())
}
