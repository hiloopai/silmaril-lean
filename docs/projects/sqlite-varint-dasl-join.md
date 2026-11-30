# SQLite one-byte varint DASL join

The [pinned ELF exporter](../../tools/sqlite-call-graph/README.md) emits
`one-byte-varint.json`. Pass this file directly to `dasl-call-graph encode`.
The exporter and codec agree on the v1 array schema, including the digest,
model ID, scope ID and node order. The codec consumes the exported JSON directly.
The one finite site, `00000000000117ba`, belongs to
`va:00000000000117b0` (`btreeParseCellPtrNoPayload`) and lists
`va:0000000000010a40` (`sqlite3GetVarint`) as its target.

| Provenance field | Value |
| --- | --- |
| Artifact SHA-256 | `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8` |
| Model | `open9-retired-near-call-common-bias/v1` |
| Scope | `sqlite-btree-parse-cell-no-payload-one-byte-first-return/v1` |

The [Lean header](../../Silmaril/Elf/Corpus/SqliteOneByteVarint/DaslJoin/Thms.lean)
joins the following evidence.

- `region` supplies a downstream `Decompile.Region` with base and bytes. Its
  separate `region_codeAt` witness binds those bytes to an executable span of
  the pinned ELF. The existing [ELF contract](sqlite-varint-elf.md) supplies the
  symbol and loaded-image evidence.
- `CallTrace` observes successful near CALLs with the common bias already
  subtracted from the pre- and post-step RIP in 64-bit arithmetic. The adapter
  selects caller ownership from the half-open code windows, spells the site as
  16 lowercase hex digits, and prefixes the caller and target addresses with
  `va:`. The resulting event uses the `call` kind. The projection is independent
  of the graph. `decoded_admitted_coverage` proves every call in every admitted prefix
  falls in those windows and satisfies the site's finite target policy, using
  the existing `callTrace_prefix` theorem.
- `export_decodes` identifies the exact checked graph from the committed
  wire literal. Lean reduces the canonical encoder's bytes to that literal,
  checks the wire bounds and applies the existing wire and value roundtrip
  theorems. The equality includes labels, targets and all three provenance
  strings. The kernel checks this equality and the prefix consequence.
- `decoded_refines` combines these facts in the generic `Refines` judgment.
  Its `ArtifactDigestMatches` premise equates the reference SHA-256 of Lean's
  included ELF bytes with the recorded digest. The upstream `K.toByteArray_eq`
  identifies those bytes with the ELF proof's kernel-readable bytes. Replay
  compares both repository ELF paths byte for byte and checks their digest
  using `hashlib`, in addition to the exporter's SHA-256 gate. This whole-file
  digest check is the external leaf. Wire equality and behavioral coverage
  are proved separately in the kernel.

The model uses the same one-byte input, placement, loaded-image and entry
premises as `callTrace_prefix`. It covers prefixes up to and including the first
outer return, without stepping from a returned state. The scope is the two code
windows along this admitted path. The whole-ELF inventory and other SQLite
execution paths are outside this certificate.

## Replay

Run from the repository root with the pinned Lean and Rust toolchains.

```sh
make check CHECK_TARGETS='+Silmaril.Elf.Corpus.SqliteOneByteVarint.DaslJoin.Thms dasl-call-graph'
(cd tools/sqlite-call-graph && cargo build --locked --release)
python3 -I tests/formats/sqlite-varint-dasl-join/check.py \
  tools/sqlite-call-graph/target/release/sqlite-call-graph \
  .lake/build/bin/dasl-call-graph
SILMARIL_REPLAY_MODULE=Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint.DaslJoin.Join \
  lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
```

Replay regenerates the graph from the pinned ELF and compares every wire byte
with the Lean fixture. The wire SHA-256 is
`16529ce2ef55c3d579cc7a10f8fc7a5abb28f09b27ce1aea60748998e2d8e7ed`.
Replay also encodes two well-formed mutations, one with a
wrong scope and one with a wrong finite target. Both must fail exact graph
verification.

The upstream work is [the Open9 prefix theorem (#5495)](https://github.com/hiloopai/silmaril-lean/pull/5495),
[the exporter (#5497)](https://github.com/hiloopai/silmaril-lean/pull/5497) and
[the DASL codec (#5499)](https://github.com/hiloopai/silmaril-lean/pull/5499).
