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

The reference is SQLite 3.54.1, Fossil check-in
[`555e07ef33f69a09…`](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76).
This repository vendors its amalgamation at
`corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`, SHA-256
`0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` (as
recorded in `corpus/sqlite/upstream.sha256`); its `SQLITE_SOURCE_ID`
(line 472) names that check-in. The line numbers below refer to that file.

| SQLite (3.54.1)                                            | Line   | Here                                              | Profile    |
|------------------------------------------------------------|--------|---------------------------------------------------|------------|
| `checkTreePage`: cell offset range, "Extends off end of page" | 83751  | `Leaf.Layout.inside`, `.minimal`                 | both       |
| "Bad cell header size" (stricter here: see "Deliberate differences") | 83764  | `Leaf.Layout.records`                  | both       |
| "Rowid %lld out of order"                                  | 83772  | `Leaf.Layout.rowids`                              | both       |
| "Multiple uses for byte" (cell overlap)                    | 83877  | `Leaf.Layout.disjoint`                            | both       |
| "Fragmentation of %u bytes reported as"                    | 83892  | `Leaf.Layout.fragments`                           | both       |
| `btreeComputeFreeSpace` bounds                             | 74923  | `Leaf.Layout.pointers`, `.content`                | both       |
| "2nd reference", "never used" (`sqlite3BtreeIntegrityCheck`)  | 83454, 84050 | `Ownership` (in `CatalogValid`)            | both       |
| Lock-byte page marked used without being read              | 83990–83991 | outside support (`PhysicalSupported.lockByte`) | both  |
| Schema load: row `type`/`name`/`tbl_name` against the parsed SQL (`sqlite3CheckObjectName`, `sqlite3_stricmp`) | 127886–127893 | `Object.Agrees` (in `CatalogValid`) | both (the database does not open) |
| "wrong # of entries in index": every non-partial index's cell count against its table's (counts from `OP_IntegrityCk`, `nRow += nCell` at 83713, stored at 84040) | 147113–147139 | `IndexCountMatches` | both |
| NOT NULL ("NULL value in", with a NaN REAL read as NULL)   | 147296 | `NotNullHolds`; NaN outside support (`RecordSupported`) | both |
| Non-STRICT type check by affinity: none for BLOB affinity; INTEGER affinity rejects numeric TEXT ("TEXT value in") | 147245, 147323–147350 | TEXT in INTEGER-affinity columns outside support (`TableDef.AffinitySupported`); the check cannot fail on what remains | both |
| `if( !isQuick )` (147379): "row … missing from index"      | 147407 | `IndexMembership`                                 | full       |
| "non-unique entry in index" (each found entry against the next in index order) | 147468 | `UniqueHolds` (agrees given `IndexCorresponds` and `IndexOrdered`) | full |
| `PRAGMA foreign_key_check` (not an integrity check)        | n/a    | `ForeignKeysHold`                                 | separate   |

## Layout

Headers (`Defs.lean`, `Thms.lean`) under `Silmaril/Formats/Sqlite/Integrity/`;
proofs under `Silmaril/Proofs/Formats/Sqlite/Integrity/`.

| Module            | Contents                                                                      |
|-------------------|-------------------------------------------------------------------------------|
| `Model`           | Decoded inputs: `Header`, `Cell` (framing and per-column values), `Leaf`, `Page`, `Database`; schema definitions with declared names and affinities, and `Interpretation`; `Policy` knobs; `Scalar` |
| `Physical`        | `LegalPageSize`, `GeometryValid`, knobs, `Leaf.Layout`, `PageValid`, `Ownership`, and their algorithms |
| `Catalog`         | Schema rows to `Object`s, `SchemaCellSupported`, `Object.Coherent`, `Object.Agrees`, `CatalogValid` |
| `Rows`            | Table rows (INTEGER PRIMARY KEY as rowid), `RecordSupported`, `AffinitySupported`, `NotNullHolds` |
| `Index`           | Expected entries from metadata and rows, `IndexCountMatches`, `IndexMembership`, `UniqueHolds`; derived `IndexCorresponds`; format-level `IndexOrdered` |
| `ForeignKey`      | `ForeignKeysHold`, the relational view and `Inclusion`                        |
| `Check`           | Support gates, `PhysicalSpec`, `QuickSpec`, `FullSpec`, `check`, `Verdict`     |
| `Layout`          | The decoder contract `Realizes` and `checkFile`                               |
| `Decoder`         | An untrusted reference decoder, `decode?`, proved complete for `Realizes` (`Thms`) |
| `FileHeader`      | `Header.Agrees`: this slice's header and `File.parseHeader?`'s agree, and passing databases are never `invalid` in `File.verdict` (`Thms`) |
| `Fixtures`        | Decoded fixtures and kernel-checked verdicts (`Thms`); byte-level checks (`Examples`); stock files (`data/`) |

## Verdicts and the supported domain

`check profile policy interp db` returns `pass`, `invalid failure` or
`unsupported gap`. It evaluates in this order:

1. **Physical support** (`PhysicalSupported`). The header page count is
   authoritative (nonzero, change counter equals version-valid-for), and the
   pages end at or before byte 2^30, so the lock-byte page is not among
   them. The database uses a rollback journal (read and write versions 1), has no
   freelist, auto-vacuum or incremental vacuum, uses UTF-8 and schema format
   1–4. There are no interior pages, no freeblocks, and every cell payload is
   local (`payloadLength ≤ maxLocal`). Otherwise the verdict is `unsupported`.
2. **Physical checks** (`PhysicalSpec`). These cover geometry, trailing data,
   one entry per header page, and every page a valid leaf. Failure gives
   `invalid`.
3. **Logical support** (`LogicalSupported`). Every record's values must
   decode. TEXT bytes that are not UTF-8 are `unsupported` (gap `text`),
   since SQLite stores TEXT unchecked. The interpretation must read every
   schema row's SQL coherently. Table records must have exactly one value per
   declared column, NULL in the INTEGER PRIMARY KEY slot, and no REAL NaN.
   No INTEGER-affinity column may hold TEXT (gap `affinity`). Indexed values
   and index records must be integers or NULL. Otherwise the verdict is
   `unsupported`.
4. **Logical checks.** Quick checks the catalog: each schema row's type, name
   and `tbl_name` agree with its SQL, plus ownership. It also checks NOT NULL,
   and every index's entry count against its table's row count. Full also
   checks that each row's entry is in each index, and UNIQUE. Failure gives
   `invalid`.

So a physically corrupt page is `invalid` even when its records could not be
read or their values not decoded. `unsupported` claims nothing. It is never a
disguised `invalid`. In particular, SQL the interpretation does not read is
`unsupported`. SQL it reads, but which disagrees with its schema row, is a
malformed schema and `invalid`.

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
  `check_full_pass_iff`: full = quick + `IndexMembership` + `UniqueHolds`;
- `FullSpec.indexCorresponds`: in a full pass each index holds exactly its
  expected entries as a multiset. It follows from the shared counts, per-row
  membership and distinct rowids (`QuickSpec.tableRows_rowids`), via
  `indexCorresponds_of_count_membership`. So stock SQLite's lack of a direct
  extra-entry scan loses nothing under the restricted exact keys.

Each component algorithm is also proved equivalent to its statement:
`legalPageSizeField_iff`, `Header.geometryOk_iff`, `cellsDisjointOk_iff`
(sort by offset, compare neighbours), `Leaf.layoutOk_iff`, `pageOk_iff`,
`ownershipOk_iff` (sort, compare with `1..pageCount`), `catalogOk_iff`,
`uniqueOk_iff` (sort NULL-free keys, compare neighbours) and
`indexOrderOk_iff`. Counts and membership are decided directly. The specifications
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
fragments, non-empty records) belongs to both profiles. SQLite's
`checkTreePage` checks key order only for table leaves (rowids). Stock
pragmas never check index key order directly: lookups rely on it, so a
disordered index can be reported as a missing row. Here index order is a
separate format-correctness predicate, `IndexOrdered` (strict ascent under the
restricted comparator, decided by `indexOrderOk`), in neither profile. The
fixture `indexUnordered` passes full while failing `IndexOrdered`. The
pointer array must end before the content area starts. This is stricter than
SQLite, which only requires `fragmented + contentStart` to reach past it.

**Ownership.** Within scope, page 1 and the root pages of the schema objects
are exactly the pages `1..pageCount`, each once
(`(1 :: roots).Perm (List.range' 1 pageCount)`). Every root is a leaf of its
object's kind.

**Index contents.** The expected contents come from the schema metadata and
the table rows only (`expectedEntries`): for each row, the indexed values
followed by the rowid (SQLite's rowid suffix). Keys are integers and NULL, so
matching is exact. SQLite's two-ULP tolerance for floating-point values and
its byte-exact text check under non-BINARY collations do not arise. Every
index in scope is ordinary and non-partial, so the shared count check applies
to all of them. UNIQUE ignores keys with a NULL column, since SQLite treats
NULLs as distinct. Here UNIQUE is stated on rows. Stock SQLite instead
compares each found entry with the next one in the index's b-tree order, and
it seeks each row's entry by key. Both stock checks therefore rely on the
index being ordered. `UniqueHolds` and `IndexMembership` match them when the
index holds exactly its expected entries (counts and membership,
`IndexCorresponds`) and is in key order (`IndexOrdered`). On a disordered
index, which neither profile rejects here, stock can miss a duplicate or
report a row missing that these statements do not. The comparator,
`Scalar = WithBot Int` (NULL first, lexicographic), is used for UNIQUE
sorting and for `IndexOrdered`.

**Names** compare with ASCII case folding, as `sqlite3_stricmp` and
`sqlite3StrICmp` do: only `A`–`Z` fold, and other UTF-8 bytes compare
exactly. This covers distinct object names, an index's `ON` table, and the
agreement of each schema row's `type`, `name` and `tbl_name` with its SQL
(`Object.Agrees`, from `sqlite3CheckObjectName`). A row spelled `QP` on `Q`
agrees with `CREATE INDEX qp ON q(p)` (fixture `caseOnly`). The index-to-table
link uses the names the SQL declares, not the row's `tbl_name`.

**Column types.** A non-STRICT table's columns are checked by affinity in
both stock profiles. A BLOB-affinity column (no declared type) has no check.
An INTEGER-affinity column must not hold TEXT that NUMERIC affinity would turn
into a number. The interpretation reports each table's INTEGER-affinity
columns (`TableDef.integerAffinity`) and must reject every other declared
type. TEXT in an INTEGER-affinity column is `unsupported`, numeric or not,
because the slice does not model SQLite's numeric-text grammar. NULL, INTEGER,
REAL and BLOB values pass the stock check, so it cannot fail in the supported
domain. A REAL NaN, which SQLite reads as NULL, is `unsupported` too.

## Deliberate differences

Each of these is intentional, so the slice rejects more than stock SQLite:

- **Pointer array.** It must end before the content area. Stock only requires
  `fragmented + contentStart` to reach past it (`btreeComputeFreeSpace`,
  line 74923).
- **Empty payloads.** `checkTreePage` reports "Bad cell header size" only for
  a non-empty payload whose header-size byte is below 2 (line 83764), so it
  accepts a zero-length payload. Here a zero-length payload has no record
  header, so the cell is unframed and the page is `invalid`.
- **Record framing in both profiles.** Every leaf cell's record header and
  body must parse (`Record.parse?`), on table and index pages alike, and in
  the quick profile too. Stock parses each table row's record header in both
  profiles (lines 147180–147200), but reads index records only in the full profile's
  seeks. So a quick check here rejects malformed index records that stock
  quick_check does not look at.
- **Index keys in quick.** Index records outside the integer/NULL key domain
  are `unsupported` in both profiles, although only the full profile compares
  keys. This is a support restriction, not an `invalid` verdict.
- **Incremental vacuum** with a zero largest root is `unsupported`, where
  stock reports it.

None of these makes a verdict claim pragma equivalence. They make `invalid`
or `unsupported` more likely, never `pass`.

## Trust boundary

- **Schema reader.** `Interpretation : String → Option Definition` gives
  each schema row's SQL text its restricted meaning. That meaning includes
  the object's name, its `ON` table for an index, and its columns' affinities.
  It sees only the SQL, never the row's other columns, which are checked
  against it (`Object.Agrees`). The slice does not parse SQL, and verdicts
  are relative to the interpretation. It must return `none` for anything
  outside the restricted language: CHECK, collations, DESC, expression or
  partial indexes, WITHOUT ROWID, STRICT, generated columns, declared column
  types other than none and INTEGER affinity, views and triggers. The
  fixture interpretation is a whitelist of the complete fixture DDL.
- **Record decoder.** `Realizes` reads varints with `Varint.readNat?`,
  record framing with `Record.parse?`, and each column's value with
  `Record.Column.value? .utf8`. These are the existing readers, reused and
  trusted.
- **Decoder.** `decode?` is untrusted. `checkFile` checks its output against
  `Realizes`, and `Realizes.unique` proves a file has at most one realizing
  database. So `checkFile_checked` and `checkFile_pass` transfer a verdict to
  every database the file realizes. The decoder is also proved complete
  within its page-count guard (`Decoder/Thms.lean`, next section). It never
  withholds a verdict from a file that realizes a database satisfying
  `PageCountGuard`, which `GeometryValid` implies. A file whose only
  realizing database fails the guard gets `undecoded`, which is no verdict.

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

`cellAt` separates framing from values. A cell without framing is the empty
cell (size 0), which the layout rejects. That covers a header or payload
outside the usable prefix, or a record header and body `Record.parse?`
rejects. A framed cell records one entry per record column. A column whose
value does not decode (TEXT that is not UTF-8) is `none`, and the cell keeps
its offset, size and column count. Such a database is `unsupported` after the
physical checks, never `invalid` because of it (`data/raw-text.db`). A spilled
cell keeps its header fields and has size 0 and no fields, which is outside
physical support. `Realizes.unique` and `checkFile_checked` are unchanged by
this split: `cellAt` is still a function of the page bytes.

## Decoder completeness (`Decoder/Thms.lean`)

`decode?` refuses a header page count above `file.length / 512 + 1`
(`PageCountGuard`), so that a bogus count does not allocate a huge page list.
That guard is the only premise:

- `decode?_of_realizes`: `Realizes file db → PageCountGuard file db.header →
  decode? file = some db`. It is built from `decodeHeader?_of_headerAt`,
  `decodeLeaf?_of_leafAt` and `decodePage?_of_pageAt`, one per contract
  layer. `decode?_eq_none_of_realizes` shows that outside the guard the
  decoder returns `none`.
- `pageCountGuard_of_geometry`: the mandatory geometry (`GeometryValid`,
  pages of at least 512 bytes inside the file) implies the guard.
- `checkFile_decode`: on such a file, `checkFile decode?` evaluates its
  `Realizes` check to true and returns `.checked (check … db)`.
  `checkFile_decode_iff` characterizes every `.checked` verdict on the file,
  and `checkFile_decode_undecoded_iff` characterizes `undecoded`.
- `checkFile_decode_pass_iff`: `checkFile decode? p policy interp file =
  .checked .pass ↔ ∃ db, Realizes file db ∧ p.Spec policy interp db`. This
  is exact at the byte level: a file the executable check does not pass
  realizes no database meeting the profile.

Completeness covers every `Realizes` witness that satisfies
`PageCountGuard`, supported or not. Without the guard such a file is
`undecoded` (`decode?_eq_none_of_realizes`). Every database meeting
`GeometryValid`, and so every passing one, satisfies it. Interior pages
and other page types are tags in both the contract and the decoder, so a
multi-page file such as `data/multi-page.db` is decoded and gets
the verdict `unsupported interiorPage`. These are completeness statements
for this decoder against this contract. Neither says what the contract
leaves unread: interior page contents, overflow chains, freeblock lists and
freelist pages. The varint, record framing and value readers remain the
trusted boundary.

## The file reader's header (`FileHeader/Thms.lean`)

`HeaderAt` reads the raw header fields; `File.parseHeader?` checks and
normalizes them. `Header.Agrees raw header` states that both denote the same
values.

- `exists_headerAt_of_parseHeader?` and `Header.Agrees.of_parseHeader?`: a
  header `File.parseHeader?` accepts is `HeaderAt` the file, and agrees with
  every header `HeaderAt` the file. `Realizes.agrees` gives the same for a
  realized database and a file `File.parse?` admits. `Realizes.pageCount_eq`
  adds that, for a physically supported database, the admitted image's page
  count is the database's page count.
- `invalid_check_eq_false_of_supported` and `unsupported_check_of_supported`:
  a file realizing a physically supported database with valid geometry meets
  no invalid condition of `File.verdict`. The only unsupported conditions it
  can meet are nonzero bytes 72–91, a partial last page and the page limit,
  none of which this slice reads.
- `verdict_ne_invalid_of_check_pass`: a file whose realizing database passes
  either profile is never `invalid` in `File.verdict`.
  `parse?_of_check_pass_exact`: under `trailing := .exact` and with zero bytes
  72–91, `File.parse?` admits it with the same page count.

`FileHeader/Checks.lean` runs both readers on the stock files in `data/`.
They agree on all six. It also shows two files the default policy passes but
`File.verdict` declines: a nonzero byte 80 and seven trailing bytes.

## Next slices: dependency order

Each step widens the contract and the decoder together, keeps
`check_pass_iff` and `checkFile_decode_pass_iff` in the same form, and moves
one `Gap` into the specification. Line numbers refer to the pinned
`sqlite3.c`.

1. **Interior pages** (types 5 and 2). A byte contract `InteriorAt` beside
   `LeafAt`: header with right child at `hdr+8`, cell pointers from `hdr+12`,
   four-byte left child per cell, rowid varint (table) or key payload
   (index). Stock: `checkTreePage` 83631, right child 83731, left child 83801,
   coverage of interior cells after the loop. Index interior cells count as
   entries (`if( pPage->leaf || pPage->intKey==0 )`, 83712), and table
   interior cells do not. `IndexCountMatches` must change accordingly.
2. **Traversal and key ranges.** Child pages reached from each root, the
   "Child page depth differs" check (83804), and rowid ranges carried through
   `maxKey` and `keyCanBeEqual` (83647, 83771). The leaf-level `rowids`
   statement becomes a statement over the in-order leaf sequence. The multi-page
   fixture already shows rowids 1–40 across leaves 3 and 4.
3. **Reachability and global ownership.** `checkRef` (83448: "invalid page
   number", "2nd reference") over every tree page. The `Ownership` statement
   generalizes from `1 :: roots` to all reached pages, still compared with
   `1..pageCount` ("never used", 84050).
4. **Overflow chains.** `checkList(…, 0, …)` (83496, called at 83790) with
   the page count from 83783, and its pages added to ownership.
5. **Freelist** (`checkList(…, 1, …)`, 83997), then freeblocks
   (`btreeComputeFreeSpace`, 74890–74907) on every page kind.

Existing byte-level results in other topics are `Machine` modules. The
`Formats` region may not import `Machine` (`regions.toml`), so they cannot be
reused here directly. Bridges go the other way, from `Machine` to these
contracts:

- `InteriorChild.MultiDivider.decoded_pointer_sources` (#5635) recovers each
  divider's pointer, left child and rowid varint from a packed 512-byte table
  interior page. It is the natural witness that `Interior.read?` agrees with a
  future `InteriorAt`, but it covers packed pages only.
- `Frontend.OrderedChunks.ordered_chunk_reads_leaf_query` (#5657) and
  `WrittenImage.encoded_image_fills` (#5638) bring one page's bytes from VFS
  reads or owned cache fills. Composed with `Realizes`, they would put these
  verdicts on bytes reached through the VFS rather than on a byte array.

## Not covered

- Interior pages, overflow chains, freeblocks, freelist trunk and leaf pages,
  pointer-map pages, auto-vacuum, WAL, UTF-16 text, and the lock-byte page.
  These are recognized (`Page.interior`, the `Gap` constructors) and
  answered `unsupported`. A database whose pages reach byte 2^30 gets
  `lockBytePage`, whatever that page holds. The models leave room for each: a new `Page` shape,
  a `Gap` that moves into the specification.
- Multi-page b-trees. Each object is a single leaf root.
- Shared by both stock profiles but excluded here: STRICT datatype checks
  (line 147307); the non-STRICT checks for TEXT, REAL and NUMERIC affinity
  (lines 147323–147350); numeric-text detection for INTEGER affinity (TEXT
  there is `unsupported`); and CHECK constraints (line 147355, unless
  `ignore_check_constraints`). They need affinity conversion and expression
  evaluation. The interpretation must reject such tables, which are then
  `unsupported`.
- Full-only stock checks that cannot arise or are excluded:
  - WITHOUT ROWID primary-key order;
  - the two-ULP floating-point tolerance ("imprecise floating-point");
  - byte-exact text under non-BINARY collations ("values differ from index").
- Also excluded:
  - real, text and blob index keys; collations; DESC; expression and partial
    indexes (partial indexes also skip the count check);
  - WITHOUT ROWID tables; virtual tables (`OP_VCheck`);
  - automatic indexes (NULL `sql`); views and triggers;
  - records shorter than the declaration (`ALTER TABLE ADD COLUMN` defaults).
- The incremental-vacuum flag with a zero largest root. SQLite reports it;
  here it is `unsupported`.
- Partial invocation (`PRAGMA integrity_check(T)`, the `aRoot[0]==0` path at
  line 83954), attached and temp databases, the diagnostic cap
  (`SQLITE_INTEGRITY_CHECK_ERROR_MAX`, 100) and message text. The verdict
  models the whole-database invocation with "ok" exactly when there are no
  errors. `Failure` and `Gap` are informative only.
- Page count and extent. Stock SQLite uses the header page count when it is
  valid, and otherwise the file size divided by the page size, rounded up. It
  ignores bytes beyond the selected extent, reserved bytes, slack, freeblock
  contents, free pages and the unused tail of a last overflow page. Here an
  invalid header count is `unsupported`, and the defaults ignore trailing,
  reserved and unallocated bytes, matching the stock behaviour in scope. The
  repository's `File.parse?` rejects a partial last page. This slice does not
  use it. `FileHeader/Thms.lean` relates the two readers' headers (see
  "The file reader's header" below).
- Foreign keys are a separate check (`PRAGMA foreign_key_check`). Only
  single-column keys are modelled. A NULL child value is satisfied, which is
  MATCH SIMPLE for one column; multi-column MATCH SIMPLE (any NULL column
  satisfies) is not modelled. Values compare by storage class and value,
  without the parent column's affinity or collation. Whether the parent key is
  declared UNIQUE (SQLite's "foreign key mismatch") is not checked.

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
`data/valid.db`, and the text fixtures mirror `data/text.db`'s table `t`. Their verdicts are kernel-checked with `decide +kernel` in
`Fixtures/Thms.lean`:

| Outcome                                  | Fixtures                                                                |
|------------------------------------------|-------------------------------------------------------------------------|
| valid in both profiles                   | `valid` (also under every tightening), `largePages` (field 1 = 65536)  |
| quick passes, full fails (equal cardinality) | `indexWrongValue` (missing row entry), `duplicateUnique` (UNIQUE)    |
| invalid in both by entry count           | `indexMissing` (2 entries, 3 rows), `indexExtra` (every row found, 4 entries) |
| full passes, index out of order (format only) | `indexUnordered`                                                   |
| invalid in both                          | `notNullViolation`, `badPageSize`, `overlappingCells`, `badFragments`, `rowidOrder`, `emptyRecord`, `orphanPage`, `badPageType`, `textNotNull` |
| unsupported                              | `interiorRoot`, `overflowCell`, `walHeader`, `interpWithoutQs` (unknown SQL), `lockBytePage`, `integerColumnText` (TEXT in an INTEGER-affinity column), `nanReal`, `rawText` (TEXT not UTF-8; its layout passes, `rawText_physical`) |
| schema row disagrees with its SQL (invalid) | `renamedIndex`, `wrongIndexTable`, `wrongType`; `caseOnly` (ASCII case only) passes |
| column affinity, positive                | `textValid` (text in an untyped column), `realInIntegerColumn`          |
| physical invalidity before logical support | `unknownSql_corrupt`, `rawTextBadFragments`                           |
| knobs                                    | `reservedTail`, `dirtyUnallocated`, `trailing 7`, `trailing 512`        |
| foreign keys independent of both         | `danglingReference` (full passes, keys fail), `notNullViolation` (keys hold, quick fails) |

`full_satisfiable` and `quick_strictly_weaker` show that neither profile is
vacuous and that the full profile is strictly stronger.

The generators in `data/README.md` write the byte fixtures with stock SQLite,
through ordinary SQL only, using 512-byte pages, a rollback journal and no
auto-vacuum. Each row names the SQLite that wrote the file and gave its
native results: Python's `sqlite3` module (SQLite 3.46.1) or the pinned
3.54.1 shell.

| File             | Written and checked by | Size | SHA-256                                                            | integrity_check | quick_check | foreign_key_check |
|------------------|------------------------|------|--------------------------------------------------------------------|-----------------|-------------|-------------------|
| `valid.db`       | SQLite 3.46.1 (Python) | 3072 | `a6be3b5dc236f8716a3e4a368b55a18edd31420e04579ab5ecd4718d0e6c1f5f` | ok              | ok          | none              |
| `foreign-key.db` | SQLite 3.46.1 (Python) | 3072 | `e29881f8905586a5fea4c7dea98255c7a12fb2b17ea273470c4bf8b481adbfcb` | ok              | ok          | `('q', 2, 'p', 0)` |
| `text.db`        | SQLite 3.46.1 (Python) | 1024 | `895204b24eb135cc4bc1e732cb2a895d2aad140f73ce9283c115df001723eeeb` | ok              | ok          | none              |
| `raw-text.db`    | SQLite 3.46.1 (Python) | 1024 | `2c25fae46817dd6530768df8c2fb15f9027060f88cc8ea31312cc0dbee0b4d6d` | ok              | ok          | none              |
| `integer-text.db`| SQLite 3.46.1 (Python) | 1024 | `ce80f5f76e3231d5ff82dbce42f5d48e967cd3ab5ada2af0fcc3fc6542293ba8` | ok              | ok          | none              |
| `multi-page.db`  | SQLite 3.54.1 (shell)  | 2048 | `90c98568c459ff2fdb74a59e196157a87e2b8cd5d24a0c769d3b133c549263fd` | ok              | ok          | none              |

`multi-page.db` was written and checked by the pinned SQLite 3.54.1
command-line shell (`corpus/elf/sqlite/x86_64`). Its table `t` has 40 rows, with
an interior root on page 2 over leaves 3 and 4. It gets
`unsupported interiorPage` here.

Here the three text files get `pass`, `unsupported text` and
`unsupported affinity`. The last two are conservative: stock reports `ok`, and
this slice makes no claim.

`Fixtures/Examples.lean` runs `checkFile decode?` on these files and on
in-memory edits of them. The edits cover:

- an index value, keeping the count (quick passes, full fails);
- a duplicated UNIQUE value (quick passes, full fails);
- the fragment byte, page type 7 and page type 2;
- a schema row's name or `tbl_name` against its SQL (`invalid`), its
  `tbl_name` in another ASCII case (`pass`), and SQL outside the whitelist
  (`unsupported`);
- `123` in place of `abc` in `integer-text.db`: numeric text that stock would
  report, `unsupported` here;
- the fragment byte of `raw-text.db`, which is still `invalid`;
- WAL versions, the page size, and the magic string;
- an unallocated byte, and appended bytes.

`multi-page.db` is checked unedited: the decoder reads all four pages, page 2
as a table-interior page, and the leaves' rowids are 1 to 40 in page order.

These are `#guard` evaluations, not kernel proofs: the kernel does not evaluate
the varint and record readers in reasonable time. The edited files are never
given to native SQLite.

## Checking

```
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.Check.Thms \
  +Silmaril.Formats.Sqlite.Integrity.Layout.Thms \
  +Silmaril.Formats.Sqlite.Integrity.Decoder.Thms \
  +Silmaril.Formats.Sqlite.Integrity.ForeignKey.Thms \
  +Silmaril.Formats.Sqlite.Integrity.Fixtures.Thms \
  +Silmaril.Formats.Sqlite.Integrity.Fixtures.Examples
# Regenerate the stock files: see Fixtures/data/README.md, then compare hashes.
```
