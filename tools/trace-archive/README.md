# Trace Archive

This standalone MIT-licensed Rust crate exposes `trace_archive::cas` and
`trace_archive::traces` and builds the `trace-archive` executable. From this
directory, use Rust 1.98.1 and run `cargo build --locked`. Run
`cargo run --locked -- --help` for the command and option reference.

```sh
trace-archive cas hash transcript.jsonl
trace-archive cas put --dry-run transcript.jsonl
trace-archive traces ingest --dry-run --source harbor --harbor-root ./jobs
trace-archive cas open archive
trace-archive cas get --store archive CID
```

Hash and ingest commands write CIDs to stdout and report progress on stderr.
Dry runs can load local scrub inputs and require no legacy CAS endpoint.

## Named stores

Configure an enrolled store in `$XDG_CONFIG_HOME/cov/config.toml` or
`~/.config/cov/config.toml` on Linux. For example:

```toml
[cas.archive]
id = "<64 hex digits from store enrollment>"
location = "s3://example-bucket/archive/"
endpoint = "https://cas.example.invalid"
aws_profile = "archive"
# ca_certificate = "certs/archive-ca.pem"
```

The profile authenticates the enrolled HTTPS endpoint and checks the 32 raw
store ID bytes in `_cov/store-id` within the namespace. An optional
`ca_certificate` selects a trusted PEM CA for that store. Relative paths resolve
against the config directory. Named downloads verify content against its digest.

## Legacy CAS endpoint

Legacy network commands require an explicit `SILMARIL_CAS_ENDPOINT` such as
`https://cas.example.invalid`. Set it in the environment or in
`~/.config/silmaril/cas.env`. The config file is relative to
`$XDG_CONFIG_HOME` when set and can be overridden with
`SILMARIL_CAS_CREDENTIALS`. Nonempty environment values take precedence.
`SILMARIL_CAS_BUCKET` defaults to `cas-v1` and `SILMARIL_CAS_REGION`
defaults to `auto`. Supply credentials with `SILMARIL_CAS_KEY`,
`SILMARIL_CAS_ACCESS_KEY_ID` and `SILMARIL_CAS_SECRET_ACCESS_KEY`, or
`SILMARIL_CAS_API_TOKEN` and `SILMARIL_CAS_TOKEN_ID`.
`trace-archive cas login` can save credentials and probe the configured endpoint.

## Retained trace archive

`trace-archive traces archive --bucket BUCKET --name NAME` uses the AWS
credential chain, with an optional `--profile`. This selects its own S3
namespace independently of the named store config and legacy endpoint.

Use `put-record` to stage typed records and `append` to publish immutable
segments under per-writer sequence numbers. `compact` folds retained segments
into a Prolly checkpoint and conditionally updates the root. `fence` advances the
compactor epoch. `rebuild --db PATH` reconstructs the SQLite projection from a
checkpoint plus retained segments, with `--full` to replay from the segments alone.

Ingestion scrubs source bytes and record metadata before publication. The archive
checks the current scrub policy at rewrite boundaries, rejects unsafe metadata
and unreadable or invalid explicit policy files, and omits original source
digests and archive provenance from the retained projection. Supply extra
known values with `--secrets-file`. The legacy `cas put --no-scrub` option
uploads original bytes and reports scrub matches.

The trace snapshot schemas and scrub policy are in
[lexicons/vc/cov/traces](lexicons/vc/cov/traces/README.md).
