# Pure replay for one clustered primary tree

[Vacuum.Clustered.replay](Defs.lean) checks supplied bytes for a fixed
in-place NONE → INCREMENTAL request without resize. It refuses INTO.
Pass an independently verified source, the proposed output bytes and
the actual INTO intent. The caller owes immutable, closed rollback
images, the effective request and the post-PRAGMA source. This API
cannot establish connection, journal or locking state.

The [clustered binder](../../Schema/Clustered/README.md) checks one sole
canonical STRICT table with declared columns (a INTEGER, v INT, b INT)
and PRIMARY KEY (b, a), WITHOUT ROWID. Identifiers can vary. Replay
requires signed catalog key 1, roots 2 → 3, three levels on both sides,
512-byte pages and zero reserve. Secondary and automatic index entries
are outside the profile.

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

## Preservation

Replay requires the existing [InPlace.Transition](../InPlace/Defs.lean)
and [geometry check](../Rebuild.lean). These preserve observation
metadata, page size and reserve, advance the cookie and counter modulo
2³², require the new version-valid-for counter and empty the freelist.

The bound names, entire ordered Wire entry list and reconstructed
declared rows must also match. Interior records may move to leaves
and vice versa. Replay.rows relates every output entry to the original
declared row at that position. Replay.lookup preserves signed tuple
lookups. reject_records rules out even an independently clean change
to the record stream. These results depend on the shared readers and
decoder. They imply no physical layout parity or general SQLite
behavior. The module generates no image and authorizes no writes.

## Reproduce

The [test](../../../../../tests/formats/sqlite-vacuum/clustered.py) pins
SQLite 3.54.1 and three SHA-256 hashes. Run from the repository root.

```sh
tmp=$(mktemp -d)
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
gcc -O0 -DSQLITE_THREADSAFE=1 -I "$src" "$src/shell.c" "$src/sqlite3.c" -ldl -lm -lpthread -o "$tmp/sqlite3"
lake build --wfail +Silmaril.Formats.Sqlite.Vacuum.Clustered.Thms
python3 -I tests/formats/sqlite-vacuum/clustered.py "$tmp/sqlite3"
```

The stock transition retains all 480 rows, including signed limits
and NULL tails. Interior counts change from 24 to 22 and the four free
pages disappear. These counts are fixture observations. The test
compares the declared projection to ordered SELECT results.

A one-byte edit of interior row 378 changes v from 4473 to 4472.
Stock and clustered full checks still pass. Replay refuses preservation.
A decrease or duplicate at that position produces a full-only order
issue. A NULL key stops projection. Other controls cover pointer-map
and freelist damage, incorrect mode, size or counter, and INTO intent.
