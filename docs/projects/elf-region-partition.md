# ELF region partition: lossless named regions over KBytes

This experiment adds an external layer that names every byte of an ELF64 file.
It proposes an ordered, lossless token partition, a branch/leaf tree over those
tokens, and an overlay table for intervals that overlap. Each part can be
checked separately. The Lean core is unchanged. The checked demo uses only
APIs already on `main`: `KBytes`, `Span`, `KDTokens` (#6691) and the
`SliceCert` lookup registry.

| Path | Role |
|---|---|
| [`tools/elf-region-partition/partition.py`](../../tools/elf-region-partition/partition.py) | Producer: ELF bytes and optional proposals to a manifest |
| [`tools/elf-region-partition/propose.py`](../../tools/elf-region-partition/propose.py) | Pluggable splitters (functions, blocks, instructions). Their output is untrusted |
| [`tools/elf-region-partition/validate.py`](../../tools/elf-region-partition/validate.py) | Independent validator with four separate verdicts |
| [`tools/elf-region-partition/transport_sqlite.py`](../../tools/elf-region-partition/transport_sqlite.py) | JSON ⇄ SQLite transport |
| [`tools/elf-region-partition/compare.py`](../../tools/elf-region-partition/compare.py) | Splitter comparison (counts and sizes only) |
| [`tools/elf-region-partition/fixture.py`](../../tools/elf-region-partition/fixture.py) | Tiny deterministic ELF64 fixture and a shifted variant |
| [`tools/elf-region-partition/render_lean.py`](../../tools/elf-region-partition/render_lean.py) | Generates the Lean fixture modules |
| [`Silmaril/Elf/RegionPartition/`](../../Silmaril/Elf/RegionPartition/) | Placement lemma and generated fixture `Defs`/`Thms` |
| [`tests/tools/elf-region-partition/`](../../tests/tools/elf-region-partition/) | Regressions and the JSON sample manifest |

## Manifest `silmaril.region-partition.v0`

The manifest is untrusted. Lean checks and `validate.py` judge it, and neither
reads producer state. All offsets are byte offsets in the file. Spans are
`offset` plus `length`, so they are half-open. Tree rows also carry
`rel_offset`, the offset from the parent's start. `kind` is the producer's
category for a row. Other producer data goes in `meta`, a JSON object of at
most 1024 bytes that no checker interprets.

* `input`: `label`, `length`, `sha256`.
* `tokens`: the primary partition. Ids are `0..n-1` in file order. Lengths are
  positive and the tokens tile `[0, length)`. Each row also has `kind`,
  `name`, `node` (its leaf in the tree) and an optional `digest`. The digest is
  a truncated SHA-256 used as a cache key, never as an equality proof.
  Padding (all-zero) and gap (nonzero, unclaimed) bytes are explicit tokens, so
  no byte is dropped.
* `cst_nodes`: a laminar tree. Each row has `id`, `parent`, `order` among its
  siblings, `kind`, `name`, `offset`, `length`, `rel_offset`, `first_token`,
  `token_count`, `leaf`, `provenance` and `meta`. Each leaf is exactly one
  token. A branch's children tile it in order.
* `views`: intervals that may overlap the tree or each other. This table lists
  every segment and section with both file and virtual-memory coordinates.
  It also holds NOBITS sections, function symbols with `alias_of` links, and
  proposal extents. `relation` says how each row meets the tree:
  * `tree`: the row is a tree node.
  * `same_span`: the row has the same bytes as `node`, for example
    `PT_DYNAMIC` and `.dynamic`.
  * `within`: the row lies inside `node` but crosses its children, for example
    `PT_GNU_RELRO`.
  * `no_file_bytes`: the row has no file bytes, for example NOBITS sections
    and `PT_GNU_STACK`.

Proposal files (`silmaril.region-partition.proposals.v0`) are bound to the
input's SHA-256. They carry function extents and cut offsets. The producer
uses them in exactly two ways:

* An extent that lies inside one section leaf becomes a child branch.
* A cut splits a leaf inside a section.

Proposals never rename or reshape a header, segment or section node. Extents
that cross a section or overlap another extent stay as views, and every
refusal is counted in `producer.refused_cuts`. The validator rejects a
heuristic node that claims a structural kind.

### Building the hierarchy

The structural intervals are the file, the file-backed `PT_LOAD` ranges, the
ELF header, each program and section header entry within its table, and each
section with file bytes. They are added in that order, and a candidate is kept
only if it nests in or is disjoint from everything kept so far. Equal spans of
different kinds nest: a `.data` that is exactly a load's file bytes becomes that
load's only child. A candidate that would cross a kept interval is recorded as
a view instead. Gaps inside every branch are filled with padding or gap
leaves. Splitter extents and cuts are applied next. Last, any leaf longer than
`--budget` is split into fixed-size `chunk` leaves. Every generated name uses
parent-relative offsets (`gap@+0x9`), so a moved subtree keeps its names.

## Four separate checks

`validate.py MANIFEST FILE` reports each verdict on its own:

| Verdict | What it checks |
|---|---|
| `coverage` | Token ids are in order, lengths are positive, and the tokens are contiguous and end at `input.length` |
| `byte_fidelity` | File length and SHA-256 match `input`, per-token digests match, and the token bytes concatenate to the file's SHA-256 |
| `shape` | One root over the file, no cycles, sibling orders `0..k-1`, children that tile their parent, `rel_offset`, consistent token ranges, leaf/token one-to-one, views that fit the file, NOBITS with no file bytes, view relations that match their node spans, aliases with equal ranges, bounded metadata, no structural kinds on heuristic nodes |
| `elf_tables` | Grammar of the ELF table tokens only: the header and each header-table entry sit where the parsed header says, and the section and segment views and section nodes agree with the parsed tables |

None of these checks covers instruction decoding, CFG recovery or semantics.
The regressions mutate manifests to fail each verdict separately. For
example, a flipped file byte fails `byte_fidelity` alone, and relabelling a
header token fails `elf_tables` alone.

## SQLite transport

SQLite carries the manifest; it is not a proof authority. The common schema in
`transport_sqlite.py` has:

* the two row tables `tokens` and `cst_nodes`;
* `views`, the overlay rows;
* `manifest`, key/value rows for `schema`, `input` and `producer`.

The `CHECK` constraints enforce positive token lengths, unique `(parent, ord)`
pairs, and JSON metadata of at most 1024 bytes. `transport_sqlite.py roundtrip`
converts JSON to SQLite and back and requires identical canonical JSON. The
JSON form is the portable format. SQLite `INTEGER` is signed 64-bit, so
addresses of 2^63 or more cannot be carried.

## Lean checks on the fixture

`fixture.py` writes a 1,160-byte ELF64 x86-64 file with SHA-256
`edebd30fbe484a84dfe1fdc698b602f3756e24917561c3ea6898ba5ef448ddb1`. It contains:

* two file-backed loads, one with a NOBITS tail;
* a `PT_NOTE` that aliases a section inside the first load;
* a `PT_GNU_STACK` with no file bytes;
* `.plt` and `.text` with two functions and an alias symbol;
* `.bss`, zero padding, four unclaimed nonzero bytes, the symbol tables and
  the section header table.

Its virtual addresses differ from its file offsets. The `--shift` variant
lengthens the note by 16 bytes, which moves every later region.
`render_lean.py` partitions the fixture with the `functions` splitter and a
64-byte budget. It writes
[`Fixture/Defs.lean`](../../Silmaril/Elf/RegionPartition/Fixture/Defs.lean) and
[`Fixture/Thms.lean`](../../Silmaril/Elf/RegionPartition/Fixture/Thms.lean). The
regression test fails if they are stale.

What the kernel checks, every fact by `decide +kernel` with no `native_decide`:

* **Placement** (`Placed.*`, 35 nodes): `bytes.readSpanLE? ⟨off, C.len⟩ = some (C.read 0 C.len)`
  for each named, position-free content definition `C`. Each is one
  little-endian number comparison. `toList_of_placed` (proved in
  `Silmaril.Proofs.Elf.RegionPartition.Placement`) turns a placement into
  `(bytes.toList.drop off).take C.len = C.toList`. `Placed.Bytes.*` applies it
  to `.text` and to the whole tree.
* **Relative offsets** (`Rel.*`): `Span.Relative.reconstruct ⟨rel, len⟩ parent = some ⟨off, len⟩`
  for every non-root node.
* **Registry**: the seven section placements are registered with
  `register_lookup` under the profile `Silmaril.Elf.RegionPartition.fixture@0`.
  The `.plt` placement is retrieved again with `lookup_cert%`.
* **Byte fidelity of the logical tree**: `Content.file.toList = bytes.toList`.
  `Content.file` is the nested append of the tree's leaves, and `bytes` is the
  canonical balanced `KBytes.ofChunks` tree. The proof is a `sameBytes`
  comparison of the two shapes.
* **Coverage through the offset index**: `index : KDTokens Kind` is a balanced
  token index over the same bytes. Its `byteSpan` equals `bytes.len`, every
  width is positive, and `leafWidths Content.file` equals its width list.
  Byte-offset lookups land on the `helper` function and on `.plt`.
* **Header fields**: `e_phoff`, `e_shoff`, `e_phnum` and `e_shnum` read from
  the `ehdr` content agree with the placed header tables.
* **Reuse** (`Shifted.*`): `.plt`, `.text` and its three children, `.data`,
  `.strtab`, `.shstrtab`, the segment branch of `.data` and the all-zero null
  section header entry are placed at their new offsets in `shiftedBytes`,
  without changing their definitions.
  `.symtab` is not reused, because its symbol values change.

The axioms are `propext`, `Classical.choice` and `Quot.sound`. A wrong offset,
or the old `.symtab` content at its shifted offset, is rejected by the kernel.
Function, gap and chunk kinds are producer tags. Lean places their bytes and
proves nothing else about them.

## Pinned SQLite ELF: splitter comparison

Input: `libsqlite3.so` from [`tools/hdd-sqlite/build.sh`](../../tools/hdd-sqlite/build.sh), 1,208,128 bytes,
SHA-256 `1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660`. The
`blocks` and `insns` splitters ran GNU objdump 2.44 (`objdump -Dzw -M intel`).
Every run passed all four verdicts and the identical SQLite round trip.

The region hierarchy without proposals has 76 tokens and 83 nodes:

* four `PT_LOAD` branches holding 26 sections and their padding;
* `.plt` (2,800 bytes) and `.plt.got` as their own section leaves;
* 11 padding tokens between and inside loads;
* the non-alloc sections and the section header table at the top level.

`PT_DYNAMIC` and `PT_GNU_EH_FRAME` are `same_span` overlays.
`PT_GNU_RELRO` is `within` the last load. `.bss` and `PT_GNU_STACK` have no
file bytes. In this file the virtual addresses equal the file offsets. The
fixture covers the case where they differ.

The splitter runs used a 4,096-byte budget. The table counts manifest rows;
the JSON and SQLite sizes are the scratch files' sizes, not costs of checking.

| Splitter | Tokens | Tree nodes | `.text` token p50 / p90 / p99 / max | Heuristic leaves | JSON | SQLite |
|---|---:|---:|---|---|---:|---:|
| regions only | 362 | 381 | 4096 / 4096 / 4096 / 4096 (budget chunks) | none | 0.63 MB | 0.34 MB |
| functions | 3,314 | 3,355 | 15 / 608 / 4096 / 4096 | 1,595 function leaves (22 functions over 4 KiB become chunk branches) | 2.1 MB | 1.1 MB |
| blocks | 54,114 | 55,583 | 12 / 30 / 69 / 524 | 52,306 blocks; 167 single-block functions | 19.9 MB | 9.5 MB |
| insns | 214,308 | 215,929 | 4 / 6 / 10 / 235 | 212,652 instructions; 15 single-instruction functions | 74.6 MB | 35.7 MB |

The cross-checks against the read-only census of #7438 (pinned SQLite block
statistics) and the function-eligibility data of #7434:

* **Extents**: 1,617 distinct function extents, with 132 symbols skipped as
  undefined or zero-size, the same counts as #7434 and #7438. All 1,617
  become `function` branches.
* **Decoding**: 212,667 decoded instruction starts with zero undecoded tail
  bytes.
* **Blocks**: 52,473 deduplicated blocks, with a 524-byte maximum.

The block and instruction counts equal #7438's. The splitter reimplements
the census's block rules as its code applies them: entries, validated
in-extent direct targets, and fallthrough after conditionals and calls. It
does not import the census script. The transfer counts differ because #7438
counts over alias rows.

Each finer splitter's heuristic boundaries contain the coarser one's. The
1,491 `gap` leaves inside `.text` are bytes between function extents. They get
no cuts, so the 235-byte maximum in the `insns` row is such a gap, not an
instruction. `.plt` has no function symbols and stays one section leaf in
every run, so no splitter claims anything about PLT stubs.

## Stacking on the generic core

Draft #7452 proposes the generic Lean core:

* `TBytes`, an index-typed tagged byte tree;
* `KBytesN`;
* `partitionCheck`, which checks an ordered, gap-free primary partition;
* `placedCheck` and `Placed`;
* `File.Denotes` for HDD images.

This experiment does not depend on that branch and duplicates none of it. Once
#7452 lands, the follow-up is:

1. Keep the manifest and both transports unchanged. Its tokens map to
   `List Span.Absolute` for `partitionCheck 0 length`, and its tree rows map to
   `TBytes` branches over those leaves.
2. Regenerate the fixture's `Content` definitions as `TBytes Kind n` values.
   `leafWidths` becomes `TBytes.widths`, and the `readSpanLE?` placement facts
   become `placedCheck` facts. `toList_of_placed` is then redundant and can be
   removed.
3. Relate the fixture to an HDD image with `File.denotesCheck`, the HDD
   relation in #7452, for the sparse page view.

## Reproduce

```sh
python3 -I -W error tests/tools/elf-region-partition/test_partition.py -v
lake build --wfail Silmaril.Elf.RegionPartition.Fixture.Thms

# Pinned SQLite ELF (outputs are large; keep them outside the repository).
bash tools/hdd-sqlite/build.sh /tmp/sqlite-elf
T=tools/elf-region-partition E=/tmp/sqlite-elf/libsqlite3.so
python3 -I $T/propose.py blocks $E > /tmp/blocks.json
python3 -I $T/partition.py $E --proposals /tmp/blocks.json --budget 4096 > /tmp/m.json
python3 -I $T/validate.py /tmp/m.json $E
python3 -I $T/transport_sqlite.py roundtrip /tmp/m.json
SQLITE_ELF=$E python3 -I -W error tests/tools/elf-region-partition/test_partition.py
```

## Limits

* The splitters are heuristic. They propose cuts at instruction starts that
  objdump reports and certify no CFG, jump table or semantics. Bytes outside
  function extents get no cuts.
* The Lean checks cover the fixture only. For the SQLite ELF, the four
  verdicts come from the Python validator. No Lean kernel check of the 1.2 MB
  file is claimed here.
* The ELF reader handles ELF64 little-endian files with ordinary header
  tables. It does not handle `SHN_XINDEX` or `PN_XNUM` escapes.
