# Clustered VACUUM with one explicit secondary index

`TwoRoot` checks a bounded conjunction on immutable images. The pure API
has no live caller. It accepts only these complete schema declarations, in
this order, with signed catalog keys 1 and 2 on both sides.

```sql
CREATE TABLE "t"("a" INTEGER, "v" INT, "b" INT, PRIMARY KEY("b", "a")) STRICT, WITHOUT ROWID;
CREATE INDEX "ix" ON "t"("v", "a");
```

The caller supplies closed rollback images, the actual INTO intent and the
source as it stands **after** the PRAGMA. The only modeled request is
in-place NONE → INCREMENTAL with default page geometry, 1024-byte pages
and zero reserve. The assigned roots for t and ix are (2,3) → (3,4).
The primary tree stores (b,a,v). The index stores (v,a,b), reusing a and
appending b. There is no third catalog root for the primary key.

## What success establishes

- [certify](Defs.lean) calls `WholeImage.read` and `ClusteredSecondary.bind`
  on each image separately. The two catalog payloads must decode to the
  exact signed keys, roles, owners, roots and DDL for those assemblies.
  The table retains its table role despite using index-family storage.
- [Certificate](Thms.lean) exposes the shared reader's exact ownership of
  the forest, overflow chains and freelist, disjoint tree pages and target
  pointer-map agreement with forward edges. Largest root is 4. Both stored
  root parents are zero. Children use their immediate tree parent.
  `Clustered.completeTree` uses validated per-page cell counts and layout.
  Each traversal covers every interior and leaf slot with multiplicity.
- `Integrity.Clustered.trace` runs on the projected owner rows. An empty
  trace gives signed (b,a) order and uniqueness without a singleton binding.
  `ordered?` checks strict order of the complete secondary tuples, NULL
  first. `corresponds?` compares their multiset with the owner projection.
  Together these imply equality to the sorted full projection. The observed
  records stay in traversal order. Projection failures, primary issues,
  secondary order and correspondence failures have separate stops.
- `replay` requires exact equality of both ordered Wire entry lists
  (including payload bytes and suffixes) and declared rows. It preserves
  each role's cell multiset and decoded secondary tuples. The unchanged
  [transition](../InPlace/Defs.lean) checks the ordered observations,
  page geometry, cookie and change-counter increments modulo 2³²,
  version-valid-for and empty output freelist.
- [prepare](Prepare.lean) calls the shared `framePlan`, `populateMaps` and
  `advanceCounter`. Its return value carries the construction equations
  and successful replay of those exact bytes. The allocation theorem
  checks the planned root addresses, independently of output certification.

These results depend on the shared reader, declarations and projections
faithfully representing the file. They do not establish a combined PRAGMA
verdict, diagnostic order, arbitrary SQL semantics, writer totality, optimal
packing, byte parity with SQLite, pager behavior or publication safety.
The singleton checker still refuses this catalog.

## Differential evidence

The [test](../../../../../tests/formats/sqlite-vacuum/two_root.py) pins three
SHA-256 digests. It prepares the Lean candidate before running stock VACUUM
on a copy. The captured post-PRAGMA bytes equal the initial source in this
fixture. The [Lean driver](../../../../../tests/formats/sqlite-vacuum/TwoRoot.lean)
uses Wire limits of 64 pages, depth 4, 1024 payload bytes and 4 overflow
pages. Both traversals have 480 records, with signed extrema and 160 NULL v
values. SQLite quick/full checks, typed primary and forced covering-index
reads, fresh index metadata and point probes agree.

| Image | Pages | Free | Interior records in each tree |
| --- | ---: | ---: | ---: |
| Source | 29 | 2 | 11 |
| SQLite | 26 | 0 | 10 |
| Lean | 28 | 0 | 11 |

Swapping tied b suffixes between leaf 17 and root 4 preserves the multiset
but fails order. SQLite quick check says ok, full reports row 259 missing,
and forced seeks return two rows for one key and none for the other.
Changing the last index value alone preserves order but fails correspondence.
Full reports row 480 missing. Applying the same edit to the owner passes
both stock checks and certification but fails replay preservation. Other
controls isolate wrong root roles, parent, storage class, catalog key,
counter, source primary order and INTO intent.

## Reproduce

The review base combines VACUUM `cae45ab73b879e5bef3586148b07efecd8fe8df7`
with secondary order `a5143c3caafe7aa95b1226c2ce685612591255d8` on
correspondence `e53aad4df7d54a049ba83773fa6862f78546c9f4`.
The unedited merge tree is `ec85f69d4f49c50c5ffaabc416f8f5e352425144`.
Run from the project root with its pinned dependencies. The regression
builds the bundled SQLite 3.54.1 shell and verifies its source ID.

```sh
lake build --wfail Silmaril.Formats.Sqlite.Vacuum.TwoRoot.Thms Silmaril.Formats.Sqlite.Vacuum.Thms sqlite_vacuum_lean
bash tests/formats/sqlite-vacuum/run.sh
```
