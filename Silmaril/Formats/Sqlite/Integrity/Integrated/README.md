# SQLite integrity: integrated verdicts on file bytes for multi-page rowid tables

This topic gives one executable verdict, `check profile interp file`, on a
database file's bytes, for a narrow class of files with **multi-page table
b-trees**. It puts together pieces that already exist and proves the verdict
exact against independent quick and full specifications. It makes no claim of
equivalence with `PRAGMA quick_check` or `PRAGMA integrity_check`; the
sections below say where it is narrower, stricter or looser.

Nothing new is read from the bytes. Pages are read only through the landed
contracts: `HeaderAt` and `LeafAt` (`Integrity.Layout`), `Interior.NodeAt`
(`Integrity.Interior`), through the table b-tree walker `Tree.walk?`
(`Integrity.Tree`, #6398), and the freelist only through the landed
`File.freelist?`. Page ownership is the landed `Ownership.Exact`, decided by
`Ownership.scan` (#6385). The row and catalog predicates are the
landed ones of `Integrity.Catalog` and `Integrity.Rows`. The leaf-only check
`Integrity.check` and `checkFile` are unchanged. On a multi-page file they
still answer `unsupported interiorPage`, and `Examples.lean` checks this.

Reference: SQLite 3.54.1, the amalgamation vendored at
`corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c` (SHA-256
`0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`). Line
numbers refer to that file.

## What is proved

For every interpretation `interp` and every byte string `file`
(`Integrated/Thms.lean`):

- `check_pass_iff`: `check profile interp file = .pass ↔ Spec profile interp file`,
  with `Spec .quick = QuickSpec` and `Spec .full = FullSpec`.
- `check_unsupported_iff`: `unsupported` exactly when `¬ Supported interp file`,
  that is, when no extraction succeeds.
- `check_invalid_iff`: `invalid` exactly when `Supported interp file` and the
  specification fails. So **an incomplete extraction is never `invalid`**, and
  `check_ne_unsupported` shows that a supported file is never `unsupported`.
- `check_full_eq_quick`, `fullSpec_iff_quickSpec`: on this class the two
  profiles agree (see "Profiles").
- `extract?_eq_ok_iff`: the walk returns exactly the extraction `Extracted`
  describes. `Extracted.unique`: a file has at most one.
- `Extracted.roots`: catalog and root completeness. The trees claimed for
  ownership are page 1 and the root of every schema object, each once, in
  schema order.
- `Extracted.rowids_lt`: each table's rows, across all its leaves, have
  strictly increasing rowids.
- `QuickSpec.owned`: on a quick pass, the landed `Ownership.classify` answers
  `owned` on the extraction's claims.
- `claims_pages`: the ownership claims are exactly the freelist's trunk and
  leaf pages and the pages of the extracted trees.
- `Extracted.of_certifyShape`, `Extracted.of_certify`,
  `check_quick_of_extracted`: a supplied extraction checked against the bytes
  gives the verdict (used for the kernel-checked fixture).
- `integrated_check_quick`, `integrated_check_full` (`Examples.lean`): the
  stock file `data/integrated.db` gets `pass` from both profiles, checked by the
  kernel.

Axioms: `propext`, `Classical.choice`, `Quot.sound` only. There is no `sorry`,
`native_decide`, `axiom` or `implemented_by`.

## The class (admission)

`Extracted interp file e` holds when every one of these succeeds. Otherwise
the verdict is `unsupported gap`, which claims nothing.

| Condition | Gap | Why |
|---|---|---|
| A header (`decodeHeader?`); UTF-8, schema format 1–4 (`Gates`) | `header` | As in `PhysicalSupported` |
| `File.parse?` gives a frame, with the header's page count, `Frame.Admitted`, not auto-vacuum (`FrameAdmitted`) | `frame` | Premise 1 of the ownership composition contract. `File.parse?` rejects a partial last page |
| `File.freelist?` reads the freelist (`freelist?`) | `freelist` | Premise 3 for the freelist; see **Freelist** below. A freelist the parser rejects, corrupt or not, is outside the class |
| Page 1 has a `TableTree` (`Tree.walk?`), so multi-page schemas are in scope | `schemaTree` | `TableTree.scope` also requires `HeaderAt`, the geometry, an authoritative page count, a rollback journal, no auto-vacuum and pages before the lock byte |
| Every schema row decodes and is read by the interpretation | `text`, `schema` | As in `LogicalSupported` |
| Every object is a table | `index` | Index b-trees (types 2 and 10) are not walked |
| Column positions are coherent | `coherence` | As in `LogicalSupported` |
| Each table object's `rootpage` has a `TableTree` | `tableTree root` | Covers overflow (`payloadLength > maxLocal`), leaf freeblocks and any tree the walker rejects |
| No interior page has a freeblock | `interiorFreeblock` | Freeblock chains are not read |
| Every row decodes, has one value per column with NULL in the rowid slot and no NaN, and no TEXT in an INTEGER column | `text`, `record`, `affinity` | As in `LogicalSupported` |

**Admission before verdicts.** `extract?` finishes every walk before any check
runs. So a tree the walker cannot read leaves the file `unsupported`. Its
pages are never reported as "never used", and no ownership verdict is given
on partial claims (`Examples.lean`, `noChild`). This is the composition
contract's premise 4.

**Unsupported conflates.** `Tree.walk? = none` means only that no tree in the
class exists. A corrupt tree (bad order, a cycle, a child out of range) is
`unsupported (tableTree root)` here, where stock reports corruption. The class
is therefore smaller than "files stock checks", and `unsupported` is never a
disguised `invalid`.

## The specifications

```
Supported interp file := ∃ e, Extracted interp file e
QuickSpec interp file := ∃ e, Extracted interp file e ∧ Checks interp e
FullSpec  interp file := ∃ e, Extracted interp file e ∧ Checks interp e ∧ indexesOf (e.objects interp) = []
```

`Checks interp e`:

| Field | Statement | SQLite 3.54.1 |
|---|---|---|
| `ownership` | `Ownership.Exact e.frame e.claims`: the freelist's trunks and leaves, one tree claim per extracted tree (page 1's, then each table's), no chains | `checkRef` "invalid page number", "2nd reference" (83448–83459); sweep "never used" (84056–84059) |
| `coverage` | each interior page's cells are pairwise disjoint and `contentStart + Σ cell sizes + fragmented = usable` (`Coverage`) | coverage pass of `checkTreePage` (83818–83894): "Multiple uses for byte", "Fragmentation of %u bytes reported as %u" |
| `names` | distinct object names, ASCII case folded | as in `CatalogValid.names` |
| `agrees` | each row's `type`, `name`, `tbl_name` agree with its SQL (`Object.Agrees`) | `sqlite3CheckObjectName` (127886–127893) |
| `notNull` | NOT NULL on every row of every table tree (`TableDef.NotNull`) | "NULL value in" (147296) |

The per-page checks inside `TableTree` (`Leaf.Layout`, `Interior.Node.Bounded`,
depth, `nodup`, range, rowid order) are admission here, since the walker
cannot tell a failure of them from a file outside its class.

**Claims.** Under `Extracted`, every payload is local (a `TableTree` leaf
condition, and table interior cells have no payload), the freelist is the one
`File.freelist?` reads, there is no pointer-map page, and the trees are page 1
and every object's root
(`Extracted.roots`). These are the composition contract's premises 2 and 3 in
this class. The claims are therefore the pages stock's `checkRef` visits on a
clean file. `Checks.ownership` stands in for "stock's ownership checks report
nothing". It is not a message-level equivalence: stock prunes at the first
bad reference.

**Freelist.** `File.freelist?` walks the trunk chain from header field 32
through each trunk's `next`. It requires each trunk's leaf count to be at most
`usableSize/4 − 2`, which is stock's "freelist leaf count too big" (83524). It
requires every trunk and leaf to be distinct, in `2..pageCount` and not the
lock page, and the total to equal header field 36, which is stock's "size is %u
but should be %u" (83555–83558). On a freelist it reads, the rest of stock's
`checkList(…, 1, …)` (83993–83999) is `checkRef` on each trunk and leaf, which
`Checks.ownership` covers. Its pointer-map checks apply only to auto-vacuum
files, which are outside the class. Free pages' contents are not read, as in
stock. A freelist the parser rejects is `unsupported freelist`, including one
stock would report as corrupt.

**Interior coverage.** A table interior cell occupies `[offset, keyEnd)`: the
four-byte left child and the rowid varint, which is `cellSizePtrNoPayload`'s
size. `Node.Bounded` already puts each cell inside `[contentStart, usable)`,
and the page has no freeblock. Under those conditions the statement is meant
to match the heap walk of 83860–83894; that correspondence is a review
argument against the C code, not a theorem. `Coverage` is new here:
`Interior.Node.Bounded` did not state it.

## Profiles

Stock `integrity_check` adds to `quick_check` only WITHOUT ROWID key order
(147203) and the per-index checks (147379: "row missing from index",
"non-unique entry"). The class has neither: WITHOUT ROWID tables are outside
the interpretation's language and indexes are `unsupported`. So both
specifications are stated, both executable profiles are proved exact, and
`check_full_eq_quick` proves they agree. The full profile is not stronger
here. It would become stronger once index trees are walked.

## Trust boundary

- **Interpretation.** `Interpretation : String → Option Definition`, as in the
  integrity topic: verdicts are relative to it, and it must return `none` for
  anything outside the restricted language (see `../README.md`, "Trust
  boundary"). The fixture interpretation is a whitelist of the fixture DDL.
- **Readers.** The varint, record framing and value readers
  (`Varint.readNat?`, `Record.parse?`, `Record.Column.value?`) are reused and
  trusted, through `LeafAt` and `Interior.NodeAt`.
- **Frame.** The ownership frame is the landed `File.parse?`'s image. Its
  `pageCount` must equal the header's (checked: `FrameAdmitted.pageCount`).
- **Freelist.** The freelist is the landed `File.freelist?`'s. That its
  trunks are exactly the chain stock's `checkList` walks is premise 3 of the
  ownership composition contract, by the parser's definition, not a theorem.
- **Contracts.** `LeafAt`, `Interior.NodeAt` and `TableTree` are the trusted
  statements of what the bytes mean, reviewed in their topics.
- **Recorded extractions.** `certify` checks a supplied extraction against the
  bytes. The supplied extraction is not trusted.

Nothing here certifies a complete file beyond these statements. In
particular, `pass` does not say the file has no corruption that stock would
report. See "Where this differs from stock".

## Where this differs from stock

Narrower (`unsupported` where stock gives a verdict):

- indexes, overflow pages, freelists `File.freelist?` rejects, auto-vacuum and
  pointer maps, WAL, files
  reaching the lock-byte page, stale header page counts, partial last pages;
- interior or leaf freeblocks (stock-written: `data/interior-freeblock.db`);
- any `TableTree` failure, corrupt or not (see "Unsupported conflates");
- the interpretation's exclusions (TEXT/REAL/NUMERIC affinity, CHECK, STRICT,
  collations, WITHOUT ROWID, views, triggers).

Stricter (`invalid` or `unsupported` where stock may pass): as for the leaf
contract. Malformed record headers and empty payloads make a leaf unreadable,
and the pointer array must end before the content area (see the integrity and
`Interior` READMEs).

Looser (`pass` where stock may not):

- `TableTree` accepts non-root pages without cells. `checkTreePage` accepts
  them too, but SQLite's cursor treats a descent into them as corrupt (see the
  `Tree` README).
- Interior pages get `Node.Bounded` and `Coverage` only. Stock's
  `btreeInitPage` and `btreeComputeFreeSpace` checks on interior pages are not
  restated separately. Of these, `Bounded` covers the pointer array, the
  content start and the cell offsets.
- `sqlite_schema`'s own rows are not type-checked. Their supported shape
  (`SchemaRow.ofRecord?`) already passes stock's non-STRICT checks.
- The row checks are the landed ones, with their documented scope (`../README.md`).

## Kernel-checked verdict on a stock file

`check` cannot be evaluated by the kernel on a file. `Tree.walk?` decodes each
leaf with `decodeLeaf?` and checks the result against `LeafAt`. The kernel
substitutes the `let`-bound cell list unevaluated, and re-decodes it for each
byte it compares. A single 3-cell leaf took 90 s, and a whole-file `decide +kernel`
ran past 130 GB. `BTree.nodes`, `rows` and `entries` are also defined by
well-founded recursion, which the kernel does not unfold.

So the executable check runs structurally recursive copies (`nodesOf`,
`rowsOf`, `entriesOf`, `orderedOk`), proved equal to the originals
(`nodesOf_eq`, `rowsOf_eq`, `orderedOk_iff`). `Examples.lean` records the
extraction of `data/integrated.db` as data, printed by `#eval` of `extract?`,
and the kernel checks it against the bytes:

1. `page_1` … `page_5`: each page's recorded contents satisfy `Tree.PageAt`
   (`LeafAt` or `Interior.NodeAt` on the page's bytes), one `decide +kernel`
   per page;
2. `recorded_shape`: `certifyShape` (header gates, frame, links, depth, page
   set, per-page validity, order, schema support, root list, row support);
3. `recorded_checks`: `quickFailure? interp recorded = none`.

`Extracted.of_certifyShape` and `check_quick_of_extracted` then give
`integrated_check_quick : check .quick interp integrated = .pass`, a theorem
about the included bytes. `integrated_extract` shows the record is what
`extract?` returns. The other files are checked by evaluation (`#guard`).

## Fixtures

All written by stock SQLite 3.54.1 through ordinary SQL; generator, hashes
and native verdicts (`ok` for both pragmas on each) in `data/README.md`.

| File | Contents | Verdict here |
|---|---|---|
| `integrated.db` | `t` (root 2, interior) over leaves 4 and 5, 40 rows; `u` in leaf 3 | `pass` both profiles, kernel-checked |
| `deep.db` | `t` over three levels (78 pages, 300 rows), `u` | `pass` both profiles (`#guard`) |
| `interior-freeblock.db` | as `deep.db` with longer rows; page 74 has a freeblock | `unsupported interiorFreeblock` |
| `indexed.db` | an index on `t(n)` | `unsupported index` |
| `overflow.db` | a 600-byte value in `u` | `unsupported (tableTree 3)` |
| `freelist.db` | three free pages after a `DELETE`: trunk 6, leaves 4 and 5 | `pass` both profiles (`#guard`) |
| `../Tree/data/three-level.db` | `v TEXT NOT NULL`, outside the language | `unsupported schema` |

Edited in memory only, never given to native SQLite (`Examples.lean`):
a NULL in `t.n` (`invalid notNull`), an unreferenced sixth page
(`invalid (ownership [neverUsed 6])`), a schema `name` disagreeing with its SQL
(`invalid agrees`), a wrong fragment count on page 2 (`invalid (coverage 2)`),
a freeblock on page 2 (`unsupported interiorFreeblock`), and a zero child
pointer (`unsupported (tableTree 2)`: no ownership verdict on partial claims).
In `freelist.db`: a freelist count of 2 for three pages (`unsupported
freelist`), and trunk 6 listing table page 2 instead of page 4
(`invalid (ownership [secondReference 2, neverUsed 4])`).

## Layout

| Module | Contents |
|---|---|
| `Integrated/Defs.lean` | `Gates`, `frame?`, `FrameAdmitted`, `Coverage`, structural traversals, `Extraction`, `Extracted`, `Checks`, `QuickSpec`, `FullSpec`, `Gap`, `Failure`, `Verdict`, `extract?`, `check`, `certify` |
| `Integrated/Thms.lean` | the theorems above, each pointing at its proof |
| `Integrated/Examples.lean` | the recorded extraction, the kernel-checked verdict, the `#guard`s |
| `Proofs/…/Integrated/Traversal.lean` | traversal equalities, soundness of `certify` |
| `Proofs/…/Integrated/Check.lean` | extraction, checks and verdicts |

## Checking

```
lake build --wfail Silmaril.Formats.Sqlite.Integrity.Integrated.Thms \
  Silmaril.Formats.Sqlite.Integrity.Integrated.Examples
scripts/check-layout.sh
```

`Examples` is expensive: its kernel checks run one after another, about
4 minutes and 21 GB peak resident memory on the machine it was written on.
The pages take most of it (single pages took 53–98 s), and the cost grows
with a page's offset in the file.

## Dependencies

Stacked on `Integrity/Tree` (#6398, head `d681a7a92d8915b8fcc55828f1269cd16b2d77de`)
and the landed `Integrity/Ownership` (#6385). No shared module is changed.
