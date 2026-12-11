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
requires signed catalog key 1, roots 2 → 3, 512-byte pages and zero
reserve. Secondary and automatic index entries
are outside the profile.

The original `replay` and `prepare` require three levels on both sides.
Use `replayWith .validated` and `prepareWith .validated` to allow
different heights. Both entry points use the same implementation with
an explicit rule in the certificate. All other bounds are unchanged.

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

Replay requires the existing [InPlace.Transition](../InPlace/Defs.lean)
and [geometry check](../Rebuild.lean). These preserve observation
metadata, page size and reserve, advance the cookie and counter modulo
2³², require the new version-valid-for counter and empty the freelist.

The bound names, entire ordered Wire entry list and reconstructed
declared rows must also match. Interior records may move to leaves
and vice versa. Replay.rows relates every output entry to the original
declared row at that position. Replay.lookup preserves signed tuple
lookups. reject_records_with rules out even an independently clean change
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
SQLite 3.54.1 and the image hashes. Run from the repository root.

```sh
tmp=$(mktemp -d)
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
gcc -O0 -DSQLITE_THREADSAFE=1 -I "$src" "$src/shell.c" "$src/sqlite3.c" -ldl -lm -lpthread -o "$tmp/sqlite3"
lake build --wfail +Silmaril.Formats.Sqlite.Vacuum.Clustered.Thms +Silmaril.Formats.Sqlite.Vacuum.Clustered.Prepare
python3 -I tests/formats/sqlite-vacuum/clustered.py "$tmp/sqlite3"
```

The test runs the Lean builder before stock VACUUM. Both outputs
pass SQLite's full check and agree on the relocated catalog and
ordered typed SELECT. All three pairs pass validated replay.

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
