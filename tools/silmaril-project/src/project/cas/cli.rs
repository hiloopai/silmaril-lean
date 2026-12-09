use std::{num::NonZeroUsize, path::PathBuf};

use clap::Subcommand;
use covalence_lib_cid::Cid;
use miette::{IntoDiagnostic, Result};

use super::{http, pack, schema::Link, site, store, verify};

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
        /// Existing standalone SQLite database relative to the project
        #[arg(long, requires = "dump")]
        sqlite: Option<PathBuf>,
        /// Static Explorer directory relative to the project
        #[arg(long, requires = "dump")]
        explorer_dir: Option<PathBuf>,
        /// Content-Security-Policy text recorded in the site record
        #[arg(long, requires = "explorer_dir")]
        site_csp: Option<String>,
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
    /// Pack a directory as a vc.hiloop.site.v1 record
    PackSite {
        /// Directory of files to serve
        #[arg(long)]
        dir: PathBuf,
        /// Block store (dir:, redb:, or car:)
        #[arg(long)]
        store: String,
        /// Files above this size become Xorb blobs (raw blocks are capped at 64 MiB)
        #[arg(long, default_value_t = 4 * 1024 * 1024)]
        xorb_threshold: usize,
        /// Absolute site path for fallback responses
        #[arg(long)]
        fallback: Option<String>,
        /// Absolute site path for not-found responses
        #[arg(long)]
        not_found: Option<String>,
        /// Absolute path prefix for immutable assets (repeatable)
        #[arg(long)]
        immutable: Vec<String>,
        /// Cross-origin isolation policy
        #[arg(long, value_parser = ["cross-origin"])]
        isolation: Option<String>,
        /// Content-Security-Policy text
        #[arg(long)]
        csp: Option<String>,
        /// Source CID to record as metadata
        #[arg(long)]
        source_cid: Option<Cid>,
    },
    /// Upload a verified site closure, update a Hosted CAS ref, and read the ref back: it must then
    /// name the site record's raw BLAKE3 CID (stderr reports it; stdout prints the site CID)
    PublishSite {
        /// Site record DRISL CID
        site_cid: Link,
        /// Local block store (dir:, redb:, or car:)
        #[arg(long)]
        store: String,
        /// Hosted data endpoint ending in /namespaces/<collection>
        #[arg(long)]
        endpoint: String,
        /// Full URL ending in /refs/<name>
        #[arg(long)]
        ref_url: String,
        /// Expected ref revision. Omit both revision options for create-only
        #[arg(long)]
        revision: Option<String>,
        /// Compare-and-swap using the current ref, or create it if absent
        #[arg(long, conflicts_with = "revision")]
        cas_current: bool,
        /// Maximum number of concurrent block workers
        #[arg(long, default_value = "16")]
        concurrency: NonZeroUsize,
        /// Do not read the ref back after the swap
        #[arg(long)]
        no_verify: bool,
    },
    /// Print the CID a Hosted CAS ref stores for a site: the raw (0x55) BLAKE3 CIDv1 of the
    /// record's digest, which the gateway also sends as `x-cas-release`
    RefCid {
        /// The site record's CID as `pack-site` prints it (DRISL), or a raw BLAKE3 CID
        cid: Cid,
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
        /// Complete control URL of the ref that names the snapshot's site record
        #[arg(long)]
        site_ref_url: Option<String>,
        /// Expected site ref revision. Omit for create-only
        #[arg(long, requires = "site_ref_url")]
        site_revision: Option<String>,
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
            sqlite,
            explorer_dir,
            site_csp,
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
                pack::ProjectionInputs {
                    dump: dump.as_deref(),
                    sqlite: sqlite.as_deref(),
                    explorer_dir: explorer_dir.as_deref(),
                    site_csp: site_csp.as_deref(),
                },
                parent,
                trust,
                judgments,
            )?;
            verify::closure(cas.clone(), snapshot, None)?;
            store::finish(&spec, cas.as_ref(), snapshot)?;
            println!("{snapshot}");
        }
        Command::PackSite {
            dir,
            store: spec,
            xorb_threshold,
            fallback,
            not_found,
            immutable,
            isolation,
            csp,
            source_cid,
        } => {
            let cas = store::open(&spec, false)?;
            let cid = site::pack(
                cas.clone(),
                &dir,
                xorb_threshold,
                site::Options {
                    fallback,
                    not_found,
                    immutable,
                    isolation,
                    csp,
                    source_cid,
                },
            )?;
            store::finish(&spec, cas.as_ref(), cid)?;
            println!("{cid}");
        }
        Command::PublishSite {
            site_cid,
            store: spec,
            endpoint,
            ref_url,
            revision,
            cas_current,
            concurrency,
            no_verify,
        } => {
            let reference = http::publish_site(
                store::open(&spec, true)?,
                site_cid,
                &endpoint,
                http::RefSwap {
                    url: &ref_url,
                    revision: revision.as_deref(),
                    cas_current,
                    verify: !no_verify,
                },
                concurrency,
            )?;
            if !no_verify {
                eprintln!("verified {ref_url}: {reference}");
            }
            println!("{site_cid}");
        }
        Command::RefCid { cid } => println!("{}", http::ref_cid(&cid)?),
        Command::Publish {
            snapshot,
            store: spec,
            endpoint,
            car_transport,
            xorb_endpoint,
            ref_url,
            revision,
            site_ref_url,
            site_revision,
        } => {
            let source = store::open(&spec, true)?;
            let site = match site_ref_url {
                Some(url) => Some((
                    url,
                    verify::site(source.as_ref(), snapshot)?
                        .ok_or_else(|| miette::miette!("snapshot has no site record"))?,
                )),
                None => None,
            };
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
            // Check both closures in their collections before either ref moves.
            // A snapshot closure already contains and checks its site record.
            let collection = |url: &str| url.rsplit_once("/refs/").map(|(base, _)| base.to_owned());
            if let Some(url) = &ref_url {
                verify::closure(super::http::collection_blocks(url)?, snapshot, None)?;
            }
            if let Some((url, site)) = &site
                && ref_url.as_deref().and_then(collection) != collection(url)
            {
                verify::site_closure(super::http::collection_blocks(url)?, *site)?;
            }
            if let Some(url) = ref_url {
                super::http::write_ref(&url, snapshot, revision.as_deref())?;
            }
            if let Some((url, site)) = site {
                super::http::write_ref(&url, site, site_revision.as_deref())?;
                println!("site {site}");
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
            super::diff::run(store::open(&spec, true)?, before, after)?;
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
            let projection = verify::fields(&value)?
                .get("projection")
                .map(|link| store::record(cas.as_ref(), super::schema::link(link)?))
                .transpose()?;
            if let Some(projection) = &projection
                && let Some(tree) = verify::fields(projection)?.get("explorer_tree")
            {
                println!("explorer_tree {}", super::schema::link(tree)?);
            }
            if let Some(projection) = &projection
                && let Some(site) = verify::fields(projection)?.get("site")
            {
                println!("site {}", super::schema::link(site)?);
            }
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
                if let Some(projection) = &projection
                    && let Some(sqlite) = verify::fields(projection)?.get("sqlite")
                    && let Some(blob) = verify::fields(sqlite)?.get("blob")
                {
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
    Ok(())
}
