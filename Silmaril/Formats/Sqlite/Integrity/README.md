# SQLite integrity: a compositional, abstract first slice

This topic specifies what `PRAGMA quick_check` and `PRAGMA integrity_check`
establish about a database, for a small, fully decoded class of databases. It
gives Lean algorithms for both profiles and proves each one exact against an
independent declarative specification. It does not claim equivalence with the
SQLite pragmas. The sections below say where it is stricter or looser.

The checks run on a decoded `Database`: header fields, page shapes, leaf cells
and their decoded records. A separate decoder contract, `Realizes`, states
what each decoded field means in the file's bytes, so a verdict on a decoded
database carries over to the file it realizes.

## Pinned semantics

The reference is SQLite 3.54.1 as vendored in this repository:
`corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`, SHA-256
`0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`
(as recorded in `corpus/sqlite/upstream.sha256`). The line numbers below
refer to that file.

| SQLite (3.54.1)                                            | Line   | Here                                              | Profile    |
|------------------------------------------------------------|--------|---------------------------------------------------|------------|
| `checkTreePage`: cell offset range, "Extends off end of page" | 83751  | `Leaf.Layout.inside`, `.minimal`                 | both       |
| "Bad cell header size"                                     | 83764  | `Leaf.Layout.records`                             | both       |
| "Rowid %lld out of order"                                  | 83772  | `Leaf.Layout.rowids`                              | both       |
| "Multiple uses for byte" (cell overlap)                    | 83877  | `Leaf.Layout.disjoint`                            | both       |
| "Fragmentation of %u bytes reported as"                    | 83892  | `Leaf.Layout.fragments`                           | both       |
| `btreeComputeFreeSpace` bounds                             | 74923  | `Leaf.Layout.pointers`, `.content`                | both       |
| "2nd reference", "never used" (`sqlite3BtreeIntegrityCheck`)  | 83454, 84050 | `Ownership` (in `CatalogValid`)            | both       |
| NOT NULL                                                   | 147278 | `NotNullHolds`                                    | both       |
| `if( !isQuick )`: "row … missing from index", "wrong # of entries" | 147379, 147407, 147115 | `IndexCorresponds`           | full       |
| "non-unique entry in index"                                | 147468 | `UniqueHolds`                                     | full       |
| `PRAGMA foreign_key_check` (not an integrity check)        | n/a    | `ForeignKeysHold`                                 | separate   |

## Layout

Headers (`Defs.lean`, `Thms.lean`) under `Silmaril/Formats/Sqlite/Integrity/`;
proofs under `Silmaril/Proofs/Formats/Sqlite/Integrity/`.

| Module            | Contents                                                                      |
|-------------------|-------------------------------------------------------------------------------|
| `Model`           | Decoded inputs: `Header`, `Cell`, `Leaf`, `Page`, `Database`; schema definitions and `Interpretation`; `Policy` knobs; `Scalar` |
| `Physical`        | `LegalPageSize`, `GeometryValid`, knobs, `Leaf.Layout`, `PageValid`, `Ownership`, and their algorithms |
| `Catalog`         | Schema rows to `Object`s, `SchemaCellSupported`, `Object.Coherent`, `CatalogValid` |
| `Rows`            | Table rows (INTEGER PRIMARY KEY as rowid), `RecordSupported`, `NotNullHolds`  |
| `Index`           | Expected entries from metadata and rows, `IndexCorresponds`, `UniqueHolds`    |
| `ForeignKey`      | `ForeignKeysHold`, the relational view and `Inclusion`                        |
| `Check`           | Support gates, `PhysicalSpec`, `QuickSpec`, `FullSpec`, `check`, `Verdict`     |
| `Layout`          | The decoder contract `Realizes` and `checkFile`                               |
| `Decoder`         | An untrusted reference decoder, `decode?`                                     |
| `Fixtures`        | Decoded fixtures and kernel-checked verdicts (`Thms`); byte-level checks (`Examples`); stock files (`data/`) |

## Verdicts and the supported domain

`check profile policy interp db` returns `pass`, `invalid failure` or
`unsupported gap`. It evaluates in this order:

1. **Physical support** (`PhysicalSupported`). The header page count is
   authoritative (nonzero, change counter equals version-valid-for). The
   database uses a rollback journal (read and write versions 1), has no
   freelist, auto-vacuum or incremental vacuum, uses UTF-8 and schema format
   1–4. There are no interior pages, no freeblocks, and every cell payload is
   local (`payloadLength ≤ maxLocal`). Otherwise the verdict is `unsupported`.
2. **Physical checks** (`PhysicalSpec`). These cover geometry, trailing data,
   one entry per header page, and every page a valid leaf. Failure gives
   `invalid`.
3. **Logical support** (`LogicalSupported`). The interpretation must read
   every schema row coherently. Table records must have exactly one value per
   declared column, with NULL in the INTEGER PRIMARY KEY slot. Indexed values
   and index records must be integers or NULL. Otherwise the verdict is
   `unsupported`.
4. **Logical checks.** Quick checks the catalog and ownership, and NOT NULL.
   Full also checks index correspondence and UNIQUE. Failure gives `invalid`.

So a physically corrupt page is `invalid` even when its records could not be
read. `unsupported` claims nothing. It is never a disguised `invalid`.

Main theorems (`Check/Thms.lean`), for every decoded database, policy and
interpretation:

- `check_pass_iff`: `check p … = .pass ↔ p.Spec …`;
- `check_unsupported_iff`: `unsupported` exactly when
  `¬ PhysicalSupported ∨ (PhysicalSpec ∧ ¬ LogicalSupported)`;
- `check_invalid_iff`: `invalid` exactly when
  `PhysicalSupported ∧ ¬ Spec ∧ (PhysicalSpec → LogicalSupported)`;
- `check_ne_unsupported`: inside the supported domain the verdict is never
  `unsupported`;
- `check_full_quick`: a full pass implies a quick pass;
  `check_full_pass_iff`: full = quick + `IndexCorresponds` + `UniqueHolds`.

Each component algorithm is also proved equivalent to its statement:
`legalPageSizeField_iff`, `Header.geometryOk_iff`, `cellsDisjointOk_iff`
(sort by offset, compare neighbours), `Leaf.layoutOk_iff`, `pageOk_iff`,
`ownershipOk_iff` (sort, compare with `1..pageCount`), `catalogOk_iff`,
`indexOk_iff` (sort expected entries, compare; check strict ascent) and
`uniqueOk_iff` (sort NULL-free keys, compare neighbours). The specifications
use quantifiers, `List.Pairwise`, `List.Perm` and `List.Nodup`. The
algorithms sort.

## Specification details

**Geometry.** `LegalPageSize n ↔ ∃ k ∈ [9, 16], n = 2^k`. The two-byte field
denotes `65536` when it is 1 (`pageSizeOfField`). The enumerated accepted
fields are exactly the fields denoting a legal size
(`legalPageSizeField_iff`). There must be at least 480 usable bytes per
page, a page count from 1 to 4294967294, and every header page inside the
file. These bounds are mandatory.

**Knobs** (`Policy`, each independent; the defaults impose nothing):

- `trailing`: `anyBytes` (the default; SQLite ignores trailing data),
  `wholePages`, or `exact`. All three sit above the mandatory requirement
  that the pages fit in the file.
- `reservedTail`: `any` (the default) or `zero`, for each page's bytes in
  `[usable, pageSize)`.
- `unallocated`: `any` (the default) or `zero`, for the bytes between the
  pointer array and the usable end that lie in no cell (the gap before the
  content area and the fragments).

No default implies zeroing. The fixtures show each knob changing the verdict
alone, and the others leaving it unchanged.

**Leaf pages.** The table leaf (type 13) and the index leaf (type 10) share
one layout statement. The physical index-leaf layout (extents, overlap,
fragments, non-empty records) belongs to both profiles. The semantic order of
index keys belongs to the full profile, inside `IndexCorresponds`
(`Pairwise (· < ·)` under the restricted comparator). SQLite's
`checkTreePage` checks key order only for table leaves (rowids). The pointer
array must end before the content area starts. This is stricter than SQLite,
which only requires `fragmented + contentStart` to reach past it.

**Ownership.** Within scope, page 1 and the root pages of the schema objects
are exactly the pages `1..pageCount`, each once
(`(1 :: roots).Perm (List.range' 1 pageCount)`). Every root is a leaf of its
object's kind.

**Index contents.** The expected contents come from the schema metadata and
the table rows only (`expectedEntries`): for each row, the indexed values
followed by the rowid. The comparator is SQLite's record order restricted to
integers and NULL. `Scalar = WithBot Int` puts NULL first, and keys of one
index (all the same length) compare lexicographically. Correspondence is a
multiset equality (no missing or extra entry, the right count) together with
strict ascent. UNIQUE ignores keys with a NULL column, since SQLite treats
NULLs as distinct.

**Names** compare with ASCII case folding, as `sqlite3StrICmp` does.

## Trust boundary

- **Schema reader.** `Interpretation : SchemaRow → Option Definition` gives
  each schema row's SQL its restricted meaning. The slice does not parse SQL,
  and verdicts are relative to the interpretation. It must return `none` for
  anything outside the restricted language: CHECK, collations, DESC,
  expression or partial indexes, WITHOUT ROWID, STRICT, generated columns,
  views and triggers.
- **Record decoder.** `Realizes` reads varints with
  `Varint.readNat?` and records with `Record.parse?` and
  `Record.Parsed.values? .utf8`. These are the existing readers, reused and
  trusted.
- **Decoder.** `decode?` is untrusted. `checkFile` checks its output against
  `Realizes`, and `Realizes.unique` proves a file has at most one realizing
  database. So `checkFile_checked` and `checkFile_pass` transfer a verdict to
  every database the file realizes. Nothing is proved about the decoder's
  completeness. A file it cannot read gets `undecoded`, which is no verdict.

## The decoder contract (`Layout/Defs.lean`)

`Realizes file db` requires each of the following:

- the magic string and the fixed payload fractions;
- each `Header` field equal to its big-endian read;
- `fileLength` equal to the file size;
- one page per header page.

Each page is selected by its page-type byte (`PageAt`). For a leaf:

- the eight-byte leaf header fields;
- each cell pointer in order;
- each cell equal to `cellAt` at its pointer, with every read inside the
  usable prefix;
- `reservedTail` and `unallocated` equal to the bytes of those regions.

An unreadable cell is the empty cell (size 0), which the layout rejects. A
spilled cell keeps its header fields and has size 0 and no record, which is
outside physical support.

## Not covered

- Interior pages, overflow chains, freeblocks, freelist trunk and leaf pages,
  pointer-map pages, auto-vacuum, WAL, UTF-16 text, and the lock-byte page.
  These are recognized (`Page.interior`, the `Gap` constructors) and
  answered `unsupported`. The models leave room for each: a new `Page` shape,
  a `Gap` that moves into the specification.
- Multi-page b-trees. Each object is a single leaf root.
- Real, text and blob index keys; collations; DESC; expression and partial
  indexes; WITHOUT ROWID tables; virtual tables (`OP_VCheck`); STRICT type
  checks; CHECK constraints (they need expression evaluation); automatic
  indexes (NULL `sql`); views and triggers; records shorter than the
  declaration (`ALTER TABLE ADD COLUMN` defaults); "imprecise floating-point"
  and "values differ from index" checks.
- The incremental-vacuum flag with a zero largest root. SQLite reports it;
  here it is `unsupported`.
- Partial invocation (`PRAGMA integrity_check(T)`, the `aRoot[0]==0` path at
  line 83954), attached and temp databases, the diagnostic cap
  (`SQLITE_INTEGRITY_CHECK_ERROR_MAX`, 100) and message text. The verdict
  models the whole-database invocation with "ok" exactly when there are no
  errors. `Failure` and `Gap` are informative only.
- Foreign keys are a separate check. Values compare by storage class and
  value, without affinity. Whether the parent key is declared UNIQUE (SQLite's
  "foreign key mismatch") is not checked.

**Relational bridge.** `relational` maps each table to its rows' values as a
`Silmaril.Relational.Database.Dynamic`. `foreignKeysHold_iff_inclusion`
proves the decoded foreign-key condition is the inclusion dependency of each
declared key over that view, given distinct names (a catalog check of both
profiles). The repository's relational model has no foreign-key notion of
its own, so `Inclusion` is stated here.

**Existing SQLite modules.** This slice reuses `File.View`,
`File.headerMagic`, `File.signed`, the varint reader and the record reader.
It does not use `TableLeaf.read?`, which accepts only packed 512-byte table
leaves, or the `SqliteVfs` page interpreter. It does not relate leaves to
`PageDatabase.Table.Represents`. A bridge would map each single-leaf root to a
one-leaf `BTreePages` tree.

## Fixtures

The decoded fixtures (`Fixtures/Defs.lean`) mirror the schema and rows of
`data/valid.db`. Their verdicts are kernel-checked with `decide +kernel` in
`Fixtures/Thms.lean`:

| Outcome                                  | Fixtures                                                                |
|------------------------------------------|-------------------------------------------------------------------------|
| valid in both profiles                   | `valid` (also under every tightening), `largePages` (field 1 = 65536)  |
| quick passes, full fails                 | `indexMissing`, `indexWrongValue` (index), `duplicateUnique` (UNIQUE)   |
| invalid in both                          | `notNullViolation`, `badPageSize`, `overlappingCells`, `badFragments`, `rowidOrder`, `emptyRecord`, `orphanPage`, `badPageType` |
| unsupported                              | `interiorRoot`, `overflowCell`, `walHeader`, `interpWithoutQs`          |
| physical invalidity before logical support | `unknownSql_corrupt`                                                  |
| knobs                                    | `reservedTail`, `dirtyUnallocated`, `trailing 7`, `trailing 512`        |
| foreign keys independent of both         | `danglingReference` (full passes, keys fail), `notNullViolation` (keys hold, quick fails) |

`full_satisfiable` and `quick_strictly_weaker` show that neither profile is
vacuous and that the full profile is strictly stronger.

`data/generate.py` writes the byte fixtures with stock SQLite, through
ordinary SQL only, using 512-byte pages, a rollback journal and no
auto-vacuum. Native results with Python's SQLite 3.46.1:

| File             | Size | SHA-256                                                            | integrity_check | quick_check | foreign_key_check |
|------------------|------|--------------------------------------------------------------------|-----------------|-------------|-------------------|
| `valid.db`       | 3072 | `a6be3b5dc236f8716a3e4a368b55a18edd31420e04579ab5ecd4718d0e6c1f5f` | ok              | ok          | none              |
| `foreign-key.db` | 3072 | `e29881f8905586a5fea4c7dea98255c7a12fb2b17ea273470c4bf8b481adbfcb` | ok              | ok          | `('q', 2, 'p', 0)` |

`Fixtures/Examples.lean` runs `checkFile decode?` on these files and on
in-memory edits of them. The edits cover:

- an index value (quick passes, full fails);
- a duplicated UNIQUE value (quick passes, full fails);
- the fragment byte, page type 7 and page type 2;
- WAL versions, the page size, and the magic string;
- an unallocated byte, and appended bytes.

These are `#guard` evaluations, not kernel proofs: the kernel does not evaluate
the varint and record readers in reasonable time. The edited files are never
given to native SQLite.

## Checking

```
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.Check.Thms \
  +Silmaril.Formats.Sqlite.Integrity.Layout.Thms \
  +Silmaril.Formats.Sqlite.Integrity.ForeignKey.Thms \
  +Silmaril.Formats.Sqlite.Integrity.Fixtures.Thms \
  +Silmaril.Formats.Sqlite.Integrity.Fixtures.Examples
python3 -I Silmaril/Formats/Sqlite/Integrity/Fixtures/data/generate.py /tmp/out   # regenerate and compare hashes
```
