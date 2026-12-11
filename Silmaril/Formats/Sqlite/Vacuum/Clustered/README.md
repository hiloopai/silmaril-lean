# Pure VACUUM for one clustered primary tree

[Vacuum.Clustered.replay](Defs.lean) checks supplied bytes for a fixed
in-place NONE → INCREMENTAL request without resize. It refuses INTO.
Pass an independently verified source, the proposed output bytes and
the actual INTO intent. The caller owes immutable, closed rollback
images, the effective request and the post-PRAGMA source. This API
cannot establish connection, journal or locking state.

The [clustered binder](../../Schema/Clustered/README.md) checks one sole
canonical STRICT table with declared columns (a INTEGER, v INT, b INT)
and PRIMARY KEY (b, a), WITHOUT ROWID. Identifiers can vary. Replay
requires equal page sizes, zero reserve and output root 3 with key 1. Secondary and automatic index entries are outside the profile.

| Replay | Generation | Page size | Height |
| --- | --- | --- | --- |
| `replay` | `prepare` | 512 | Three levels |
| `replayWith .validated` | `prepareWith .validated` | 512 | Independently checked |
| `replaySized .source` | `prepareSized .source` | From source | Independently checked |

These entry points still require source root 2 and signed catalog key 1.
To derive the source root from the bound catalog, use
`replayCatalog policy .source` and `prepareCatalog policy .source`.
The two opt-in policies require complete traversal evidence and keep
the legal source page size. Neither takes a requested output size.

| Policy | Source → output catalog rowid | Original transition |
| --- | --- | --- |
| `.keep` | 1 → 1 | Required |
| `.twoToOne` | 2 → 1 | Provably false |

## Which bounds come from the transition?

[File.parseHeader?](../../File/Defs.lean) decodes the legal powers of
two from 512 through 65536, including the two-byte value 1 for 65536.
[Options.geometry](../Rebuild.lean) with no overrides and zero reserve
keeps the original size. Replay.pageSize proves legality from that
check and equality from InPlace.Transition. The writer already uses
the target's usable size. The 512-byte restriction belongs to the
original wrappers.

[Supported.observation](../Admission.lean) retains signed catalog keys
and omits physical root numbers. The transition requires the same key.
The decoder binds each catalog root to its own image. Verified.rootOwned
derives an in-bounds, unreserved tree claim at that signed root.
Verified.owned gives exclusive ownership. Replay.declarations identifies
both complete catalog records with the same owner, kind and SQL at
their respective roots. Replay.catalogKeys gives the two signed keys.

Replay.catalogRoots retains the fixed-root result for the original wrappers.
For one rooted object, the allocator takes ordinal 2. The first map
occupies page 2 and the lock page lies beyond page 3 for any legal
size. Replay.allocation proves agreement of the assigned page and
planned largest root with the output root. Replay.rootEntry derives
the actual largest root and root entry with parent 0 from the output
catalog, tree claims and checked map.

## When the catalog rowid changes

The [SQLite 3.54.1 amalgamation](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
explains the singleton case. `sqlite3RunVacuum` attaches an initially
empty database and executes the rooted table's SQL there (lines
162389–162486). There is only one eligible declaration. Its table name
is outside the reserved `sqlite_` namespace. `sqlite3StartTable` reserves
a schema slot with `OP_NewRowid` (128182–128222). On an empty catalog
that opcode chooses 1 (102059–102066). `sqlite3EndTable` fills the same
slot by rowid (129760–129775). No source catalog key is copied. This
argument assumes the pinned build, a fresh catalog, unchanged DDL and
successful ordinary execution. It needs no ordering assumption about
multiple declarations. It is not a proof of the SQLite C code.

`sqlite_schema.rowid` is observable even though the user table is
WITHOUT ROWID. For `.keep`, Replay.keep establishes the original
InPlace.Transition. For `.twoToOne`, CatalogRule.plan changes only the
sole catalog key in the writer input and comparison view. The
immutable source, raw payload, header and binding stay intact.
Replay.rewritten gives exact observation equality after this single
substitution. Replay.changed proves inequality of the real observations
and failure of the original transition. The original geometry and
header checks still apply because the plan uses the source image.
Neither policy renumbers user keys or accepts another source key.

## Evidence on each image

[verify](Defs.lean) uses WholeImage.read and Schema.Clustered.bind.
It projects the rows once and uses the original
[clustered full trace](../../Integrity/Clustered/README.md). Only
an empty unlimited view with zero total passes. Physical, declaration
and projection stops retain their reasons. A completed nonempty view
is returned as issues.

[Verified.full and pass](Thms.lean) use check_projected and check_eq_run
to establish the empty check and run on the exact binding and bytes.
Verified.keys uses full_iff for signed key order and uniqueness.
Verified.owned and Replay.mapped retain physical ownership and output
pointer-map agreement with the forward claims of that same snapshot.

The ordinary [WholePlan.bound](../WholePlan/Defs.lean) assumes a logical
table has table-family storage. Here the sole clustered binding already
ties the page-1 declaration to an index-family assembly. Match its signed
catalog key, owner, root and complete SQL against the decoded raw
catalog record. Verified.db uses the actual file header, catalog payload,
WholePlan.contents and claims from that assembly. There is no new
tree reader, report producer or change to the ordinary resolver.

## Record coverage when height changes

[WholeImage.layoutOk](../../Integrity/WholeImage/Defs.lean) requires
uniform leaf depth on each tree, local page coverage, index records
and a traversal length equal to the sum of header cell counts.
Verified.height gives a successful depth between 1 and the shared
maximum of 20. Wire's resource limits also apply.

The partial Wire reader exposes no kernel equality between the length
of each assembled cell list and its header count. The validated rule
checks that equality on the existing page evidence. The
[proof](../../../../Proofs/Formats/Sqlite/Vacuum/Clustered.lean)
uses induction on the actual [Wire tree and interleaving](../../BTree/Wire/Tree/Defs.lean).
Each child contributes its traversal and each interior cell contributes
at most one entry. The same holds for leaf cells. Thus the traversal
can only use the projected slots, with their multiplicities. The
checked counts force it to use them all.

Verified.complete states that the ordered entries wrapped in `some`
are a permutation of all page slots projected by `cellEntry?`,
including every interior slot. A missing projection would contribute
`none` and violate this result. Replay.cells transfers the permutation
across the two assemblies using exact ordered entry equality. Neither
proof compares heights or assumes a particular layout. The result is
relative to the assembled page evidence and shared byte readers.

## Preservation

Replay on the selected plan requires [InPlace.Transition](../InPlace/Defs.lean)
and [geometry check](../Rebuild.lean). These preserve observation
metadata, page size and reserve, advance the cookie and counter modulo
2³², require the new version-valid-for counter and empty the freelist.

The bound names, entire ordered Wire entry list and reconstructed
declared rows must also match. Interior records may move to leaves
and vice versa. Replay.rows relates every output entry to the original
declared row at that position. Replay.lookup preserves signed tuple
lookups. reject_records_catalog rules out even an independently clean change
to the record stream. These results depend on the shared readers and
decoder. They imply no physical layout parity or general SQLite
behavior.

## Candidate generation

[Vacuum.Clustered.prepare](Prepare.lean) takes source bytes, reader
limits and INTO intent. It checks the same source profile before
allocation. The caller owes the same request and snapshot premises
as for replay. No CLI path calls this function.

[framePlan](../Rebuild.lean) uses the existing detached rebuild's
index encoder on the ordered primary records. Root ordinal 2 maps to
page 3, leaving page 2 for the pointer map. The catalog root is
rewritten to the assigned page. [populateMaps](../WholePlan/Maps.lean)
derives immediate parents from the provisional image. After advancing
the counter the builder calls replay with the same rule on the final bytes.

Candidate.verified and Candidate.generated link those bytes to the
source and the three construction steps. Candidate.replayed records
the successful call, so Candidate.checked carries all the preservation
and physical evidence above. There is no guarantee of success for
every verified input. Neither API authorizes writes.

## Reproduce

The [test](../../../../../tests/formats/sqlite-vacuum/clustered.py) pins
SQLite 3.54.1 and the original 512-byte image hashes. Run from the repository root.

```sh
tmp=$(mktemp -d)
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
gcc -O0 -DSQLITE_THREADSAFE=1 -I "$src" "$src/shell.c" "$src/sqlite3.c" -ldl -lm -lpthread -o "$tmp/sqlite3"
lake build --wfail +Silmaril.Formats.Sqlite.Vacuum.Clustered.Thms +Silmaril.Formats.Sqlite.Vacuum.Clustered.Prepare
python3 -I tests/formats/sqlite-vacuum/clustered.py "$tmp/sqlite3"
```

The test runs the Lean builder before stock VACUUM. Both outputs
pass SQLite's full check and agree on the relocated catalog and
ordered typed SELECT. At 512 bytes all three pairs pass validated replay.

| Rows | Levels | Interior records before | Lean after | SQLite after |
| ---: | --- | ---: | ---: | ---: |
| 480 | 3 → 3 | 24 | 23 | 22 |
| 240 | 3 → 2 | 23 | 11 | 11 |
| 1 | 1 → 1 | 0 | 0 | 0 |

The original builder still refuses the 240-row case after packing.
Its 480-row candidate matches the opt-in builder byte for byte. Lean
uses 29 pages and SQLite uses 28. Both clear the four free pages.

Swapping the right children of pages 3 and 28 and repairing their
map entries leaves uneven leaf depths. Replay stops at the layout
check. A repeated child, a wrong immediate parent and an exhausted
reader depth budget also fail. Changing an interior value from 4134
to 4135 in the two-level Lean output passes both full checks but
fails preservation.

A one-byte edit of interior row 378 changes v from 4473 to 4472.
Stock and clustered full checks still pass. Replay refuses preservation.
A decrease or duplicate at that position produces a full-only order
issue. A NULL key stops projection. Other controls cover pointer-map
and freelist damage, incorrect mode, size or counter, and INTO intent.

At 1024 bytes the same 480 rows use 17 pages, including two free
pages. Both outputs have 15 pages, zero free pages and 11 interior
records, down from 12. The original 512-byte wrappers refuse this
pair. Source-sized replay still refuses a stock resize, a damaged
root map and a clean interior payload edit. Stock-clean sources
with reserve 8, key 2 or root 3 still fail the original wrappers.

The 1024-byte catalog tests independently exercise roots 2 → 3 and
3 → 3 at key 1, and key 2 → 1 at roots 2 → 3. Direct SELECT compares
`rowid`, `_rowid_`, `oid`, and lookups of keys 1 and 2 on each image.
A clean target keeping key 2 satisfies the original transition but
fails the rewrite. A changed owner or interior payload also fails.
Redirecting the source catalog to an intact leaf fails ownership.

Append `--all-sizes` to the Python command to repeat the 480-row
comparison at every legal size. The ordinary regression uses 512
and 1024 to keep the test short.
