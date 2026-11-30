# `vc.cov.traces`

Lexicons for agent-trace snapshots stored in the `cas-v1` content-addressed store by `trace-archive traces`.
These are Covalence BDASL records:
- **Encoding:** deterministic DAG-CBOR (codec `0x71`). Map keys are sorted by length and then bytewise, integers use the shortest encoding, and there are no floats.
- **Links:** tag-42 CIDs with a BLAKE3 multihash, `bafyr4i…`. File contents are separate `raw` blobs, `bafkr4i…`.
- **Type:** every record carries `$type` (`vc.cov.traces.snapshot`).

The NSID authority is `cov.vc`; the lexicons will be published under `traces.cov.vc` later.

Trace writes use the scrub policy loaded for the current command. Supply any
additional policy files with `--secrets-file` on each ingest, archive, or index
write. An unreadable policy stops the command. A tightened policy takes effect
on the next rewrite. Compaction, fencing, and catalogue rebuild refuse a
retained cut containing restricted identities, including writers with only
record entries. Rebuild also refuses records that would need redaction, since
their CIDs identify the exact retained bytes. Index publication checks the
replacement image and its named key before upload.

Immutable historical objects keep the bytes written under their original
policy. References to those objects remain content-addressed.
