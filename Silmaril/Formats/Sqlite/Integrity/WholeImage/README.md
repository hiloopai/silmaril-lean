# Whole-image SQLite integrity adapter

This is an opt-in API over the shared b-tree, overflow, freelist and
pointer-map readers. It has two admission stages. Existing integrity and
VACUUM entry points are unchanged.

## Calling the adapter

Names below are relative to `Silmaril.Formats.Sqlite.Integrity.WholeImage`.
See [physical admission](Defs.lean), [logical reports](Report.lean) and
[theorems](Thms.lean).

| Entry point | Success |
|---|---|
| `checkOwnership free trees chains edges` | For a mixed traversal, `.ok ()` establishes exact ownership relative to the supplied claims and pointer-map agreement when applicable. The caller must obtain all roots, forward edges and chains from the same image. |
| `read file limits` | Returns a `Snapshot file limits`. This path derives roots from the schema and collects all claims and links using the shared reader. It makes no logical index claim. |
| `inspect schema snapshot` | Reuses the snapshot's assemblies and returns a `Checked` value with a complete trace and checked table predicates. A successful inspection can contain violations. |
| `scan schema file limits` | Composes `read` and `inspect`. |
| `run schema file profile budget limits` | Returns `Except Stop Report.View`. **Only** `.ok ⟨[], 0⟩` passes. Use `.full .unlimited` for the complete full view, or `.quick` / `.full` with `.limited n`. The default budget is 100. |

These requests cover the whole main image. For partial requests and token
handling see the original [report API](../Report/README.md). The new path
does not replace its verdicts or its support predicate. Callers wanting
several observations can call `scan` once and use `Report.observe` on
`Checked.trace`. The limit changes the number of visible issues, with
zero selecting the default. It does not change the work done on the image.

## Evidence and trust boundary

The caller supplies an immutable snapshot free of hot journals, WAL effects
and concurrent modifications. `headerOk` requires rollback format, schema
format 4, UTF-8 and an authoritative page count matching the physical extent.
Reserved tails must be zero. Empty uninitialized databases, legacy headers
and unknown codec metadata are outside this profile.

1. `Freelist.admitBytes` retains the parsed image and freelist. The page-1
   table supplies every catalog row in order. Physical admission requires
   rooted table/index rows. Automatic index rows may have NULL SQL.
   Rootless objects and virtual tables without storage are excluded.
2. Every `ReadTree` records a successful `BTree.Wire.Tree.assembleImage`
   call on that image and root. `layoutOk` checks that the claim names
   the same root as the assembly. It also checks uniform leaf depth,
   the number of projected entries, pointer/content boundaries and the
   existing `BTree.Rowid.checkSpace` check on each usable page. Table
   separators participate in `Tree.Entry.Step` but contribute no rows.
   `Forest.complete` and `Forest.roots` tie the objects to all decoded
   schema cells and their root numbers.
3. Each assembly supplies tree and overflow claims. Immediate child edges
   come from `PageEvidence.children`, including the rightmost child.
   Ordinary images require `Ownership.classify = .owned`. Auto-vacuum
   images require [PointerMap.checkClaims](../PointerMap/README.md) to
   succeed. Its classifier gate, largest-root check and entry checks remain
   intact. In particular, a missing parent cannot be filled in by reading
   the pointer map itself.
4. Logical admission requires a trusted `Report.Schema` interpretation,
   column names and CHECK semantics. Unknown declarations must return
   `none`. The existing catalog coherence and row support checks apply.
   The row adapter uses logical cells whose offsets and sizes are unused.
   Physical spans stay in the assembly. Index records are decoded in
   traversal order, including those stored in interior pages.

`Snapshot.parsed`, `Snapshot.owned` and `Snapshot.mapped` establish
image identity, the exact partition and conditional pointer-map agreement.
`Snapshot.catalog_root_mapped` ties each decoded catalog row on an admitted
auto-vacuum image to a root greater than 1 with stored entry `(.root, 0)`.
These statements and assembly provenance are relative to the shared
executable readers. They do not independently verify the readers' byte
semantics, the meaning of DDL or the safety of writing an output image.

The logical stage supports rooted rowid tables and explicit ascending
integer/NULL keys with integer rowid suffixes. Index order is a shared
admission condition. `index_projection` and `index_records` give the
position-by-position key projection and length. `Quick` requires row
constraints and equal counts. `Full` adds `Corresponds` for every index,
including strict order, multiset equality with expected entries and UNIQUE
on NULL-free keys. A runtime audit requires each mode's empty trace to
agree with its independent predicate. Disagreement returns a stop.

WITHOUT ROWID, automatic indexes, partial or expression indexes,
collations, text and real keys, STRICT typing and general DDL are outside
logical admission. A storage-only snapshot may still be available.
Foreign keys remain a separate check.

## Table order on a fresh connection

[TableOrder.order](TableOrder.lean) selects the traversal for logical
reports only. Physical claims, forward edges and the schema forest stay
in catalog order. The input must follow schema rowid order, as obtained
from the same snapshot. Each table travels with its complete assembly.
The index list and row traversal within each table are unchanged.

| Rooted user tables | Default logical order after catalog agreement |
|---:|---|
| 0–3 | Reverse catalog order, with the existing index and declaration checks |
| 4–29 | First hash resize under the profile below |
| 30 or more | `.unsupported "schema hash order"` |

For 4–29, every object must have nonempty SQL, a matching root above 1,
and exact agreement on type, name and owner. Names must match
`[A-Za-z_][A-Za-z0-9_]*` and exclude the case-insensitive `sqlite_`
prefix. Multiple explicit indexes may follow their exactly named table.
The [pinned schema limit](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L148622)
is 10,000,000 objects including root 1. Failure of this profile returns
`.unsupported "schema hash profile"`. Earlier physical, declaration
and catalog checks can stop first. The caller still owes a faithful
interpretation of ordinary tables and supported indexes. The separate
[Rootless](../Rootless/Defs.lean) and [Report.collect](../Report/Run.lean)
size restrictions remain in force.

SQLite 3.54.1 [seeds the main schema](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L148670)
under the name [sqlite_master](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L16444)
and [loads rows in rowid order](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L148816).
Explicit indexes do not add table hash entries. At the fourth user table,
the [growth rule](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L39333)
requests 15 buckets for five entries. The [hash implementation](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L39123)
reinserts the old traversal, including the implicit schema table, then
inserts the incoming table. Each insertion precedes the first member of
its bucket or starts a new bucket at the global head. The model removes
the implicit entry only after all insertions. The next growth condition
is met at 31 entries including the implicit one.

This models a fresh main schema with a successful first allocation
yielding 15 buckets. SQLite uses the actual allocation size and can
continue after a failed resize. The file cannot attest to the allocator
or the connection's history. Neither is covered by the order proofs.

`TableOrder.order_small`, `order_first` and `order_large` specify the
three branches. `order_perm` preserves multiplicities and
`order_binding` identifies the originating object and assembly in
both directions. `order_mapM` transports a successful per-table
projection to catalog order up to permutation. `logical_perm` preserves
both predicates on complete table data. The messages at a given limit
can change with order. `issues_phases` gives the exact concatenation of
all count discrepancies followed by all row groups, matching the
[pragma phases](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147074).

### Explicit index order

During the same fresh load, SQLite's [parser](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L185658)
gives explicit `CREATE INDEX` and `CREATE UNIQUE INDEX` the conflict
policies `OE_None` and `OE_Abort`, respectively. The
[index builder](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L131346)
prepends each index to the owner's `pIndex` list. It moves REPLACE
indexes to the end. That step cannot reorder these two explicit forms.
Automatic constraint indexes have [different creation and coalescing rules](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L131177)
and remain outside the interpretation. In particular the caller must
decline table constraints that create implicit indexes. A NULL-SQL
catalog row cannot become an interpreted object.

The pragma follows the owner's links for [counts](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147120)
and then for [each row in full mode](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147381).
The separate index hash can grow without changing these links. Other
tables and their indexes can interleave in catalog rowid order, provided
each index follows its own table. Root numbers and alphabetical order
do not determine this traversal.

- `TableOrder.order_expanded` fixes table traversal from the table
  pairs alone on success. `supported_index` gives exact index name,
  owner spelling, assembly root and an earlier matching table.
  Above three tables, `orderFor_supported` establishes the shared
  checks under either path. `supported_limit` bounds all objects
  including root 1. `orderFor_iterative` computes the scheduled
  order from table pairs alone on the admitted profile.
- `IndexOrder.select_links` equates the executable reverse-and-filter
  sequence with a fold that prepends each matching index as it arrives.
  `select_reverse`, `select_perm` and `select_binding` preserve every
  matching index/assembly pair with multiplicity. `select_mapM` carries
  a successful per-index projection back to catalog order up to
  permutation. `index_binding` identifies its definition and tree claim.
- `catalogItems_binding` preserves each interpreted schema cell and
  its complete assembly in forest order. `Checked.bindings` gives the
  resulting permutation of table/assembly pairs and the exact sequence
  of definitions and tree claims in the checked report. Each table's
  index sequence is the prepend fold over that same catalog.
- `logical_indexes` preserves both predicates under a permutation of
  complete index data on one table. Diagnostic order, including which
  error is visible first, can change. Physical ownership is unchanged.

### Opting into iterative resizing

`inspect`, `scan` and `run` accept a final optional `allocation`
argument. Omitting it selects the table above, including its refusal
at 30 tables. For example, with the `WholeImage` namespace open,

```lean
inspect schema snapshot (some TableOrder.Allocation.success)
run schema file .full .unlimited limits (some TableOrder.Allocation.success)
run schema file .quick (.limited 2) limits (some ⟨[31]⟩)
```

An `Allocation` is a **caller-supplied model of the connection**.
Each number in `denied` is a total entry count at which a table-hash
allocation fails. Counts include root 1 and the incoming table. The
list is consulted only for actual growth attempts. All other requests
must succeed with the requested number of usable buckets. `.success`
has an empty denial list. Misstating the schedule can change the message
at a particular limit. The API cannot infer or authenticate a schedule
from a snapshot. It assumes a fresh, insertion-only main schema and
successful allocation of all hash elements, schema loading and pragma
execution. Larger usable bucket counts, custom connection limits and
incremental schema mutations are outside this contract.

`TableOrder.orderFor` keeps the same 0–3 path and applies the same
catalog restrictions above three tables. The expanded branch checks
SQLite's [schema object limit](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L148622)
of 10,000,000 including indexes and root 1. Through 29 tables the
original profile refusal applies. At 30 or more, exceeding the limit returns
`.unsupported "schema object limit"`. This also keeps the growth
arithmetic within SQLite's unsigned 32-bit range. There is no additional
table-count cutoff on this path.

`traverse` folds over the remaining pairs after the initial linear
list. On the pinned x86-64 build, at total count `n ≥ 5` exceeding
twice the current bucket count, the requested size is
`min (3*n) (1024/16)`. The [allocator rule](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L39186)
uses actual usable bytes divided by bucket size. A denied allocation
leaves the old traversal intact for insertion. The next insertion
reevaluates growth. On success, reinsert the global traversal including
the implicit slot using the new modulus. An equal capped request leaves
the list untouched. With all requests successful, the second resize at
30 user tables yields 64 buckets. At 128 the growth condition holds
again but the capped size is unchanged. Hashing uses unsigned 32-bit
wrap after adding each byte masked by 0xdf and multiplying by 0x9e3779b1.

The [public theorems](Thms.lean) distinguish order from verdicts.

- `resize_denied` and `resize_capped` give exact no-op states.
  `traverse_perm`, `orderFor_perm` and `orderFor_binding` preserve
  the single implicit slot during traversal and all complete user pairs.
- `orderFor_small` is independent of the schedule. Through 29 tables,
  if count 5 is not denied, `orderFor_agree` and `materialize_agree`
  recover the original projection including its refusals.
  `Checked.trace_agree` gives identical complete traces on success.
- `Checked.reschedule` proves that after one completed inspection,
  inspecting that snapshot with any explicit schedule also completes.
  A completed inspection can report errors. This statement concerns
  the pure checker and does not imply SQLite allocation success.
  `inspect_snapshot` identifies the original snapshot.
  `materialize_perm` gives a permutation of complete table data for
  two successful projections of that snapshot. `Checked.project_perm`,
  `Checked.same_total` and `Checked.same_pass` preserve the complete
  issue multiset, total and pass decision within a profile across
  completed inspections. Counts still precede row groups. No equality
  of capped messages across different schedules follows.

## Reports and limits

For a fixed allocation argument, `pass_iff` requires a successful scan and the chosen logical predicate.
`full_implies_quick` works across budgets. `recover` reconstructs every
mode and budget from unlimited full, including stops. `recap` applies only
within a profile and orders effective limits. Quick projection precedes
truncation. See the [counterexamples](../Report/Thms.lean) to reversing
those operations.

`read_stop` propagates every physical refusal through every observation.
`Stop.tree root (.limit why)` preserves per-tree page, depth, payload and
overflow limits separately from structural errors. Ownership conflicts and
pointer-map discrepancies are typed stops without SQL success rows. This
path does not format physical errors as SQLite rows.

For each root the [shared assembler](../../BTree/Wire/Tree/Defs.lean)
consumes a finite cell list in `readCells` and a finite sibling list in
`buildAll`. Every descent from `build` increases the depth, bounded by
`maxDepth`. A successful page claim adds a fresh page to the visited
list, bounded by `maxPages`. Page 1 yields a finite list of catalog rows,
so only finitely many roots are attempted. This is an operational
termination argument. The shared recursion uses Lean's `partial` and
reader termination remains outside the kernel proofs. The adapter
bounds its own height check by 20 and uses finite lists for all logical
work. Unlimited removes only the diagnostic cap. Materialization, list
search, order checks and the independent audit can require quadratic
work. Per-tree limits do not bound aggregate memory or elapsed time.

## Reproduction

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms +Silmaril.Formats.Sqlite.Integrity.Rootless.Thms sqlite-whole-image-regression
python3 -I tests/formats/sqlite-whole-image/check.py
make check CHECK_TARGETS='sqlite-whole-image-regression +Silmaril.Formats.Sqlite.Integrity.Rootless.Thms +Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms sqlite-reports-regression +Silmaril.Formats.Sqlite.Integrity.PointerMap.Checks sqlite_vacuum_lean'
```

The [test driver](../../../../../tests/formats/sqlite-whole-image/SqliteWholeImage.lean)
uses an exact DDL whitelist. The [suite](../../../../../tests/formats/sqlite-whole-image/check.py)
checks [snapshot hashes](../../../../../tests/formats/sqlite-whole-image/fixtures.sha256),
the vendored shell and library hashes and the
[SQLite 3.54.1 source ID](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76).
Fresh writable connections to disposable copies retain CHECK constraints.
Ordered SQL strings and row boundaries are compared without normalization.
The largest signed SQLite limit stands in for unlimited only on these
fixtures with smaller known totals. Totals and truncation flags are
additional Lean metadata.

Coverage includes interior index entries, 110 spilled integer keys across
two pointer maps, table overflow and freelists, 512-byte pages with a
32-byte reserve, 65536-byte pages, count and membership errors, repeated
UNIQUE keys, nullable keys and a mixed CHECK/index failure. Separate
controls exercise storage-only admission, wrong index order, shared roots
and resource refusal. This is finite differential evidence. It makes no
universal SQLite parity claim.

The table-order controls compare complete ordered name/root bindings
against both main `IntegrityCk` vectors with root 1 removed. The original
claims must still follow schema rowid order. Clean and NOT NULL controls
cover 3, 4, 5 and 29 tables. A collision with `sqlite_master` at five
tables distinguishes the historical name from `sqlite_schema`. The
four-table indexed controls cover roots moved by SQLite VACUUM and two
count errors followed by mode-specific row errors. For the 19 admitted
images the suite checks 255 exact observations at zero, every positive
limit through one beyond the total, and unlimited. It also compares the
default SQL rows with budget zero. On the default path both 30-table images stop even at
limit 1. Their SQLite rows are checked separately. Additional stops
cover an index preceding its owner, an automatic REPLACE index,
non-ASCII names, spelling disagreement, shared ownership, a view
and exhausted page limits.

The stock-clean control has four canonical STRICT tables, a composite
UNIQUE and an ordinary index on the same table, and five overflow
pages. The test whitelist uses the existing STRICT column reader for
these rows. Two further layouts create five indexes in competing
orders. Each inconsistent copy gives four count errors, a shared
NOT NULL failure and seven full-only row failures. Moving one index
catalog row while retaining every name/root pair changes the first
reported error. These controls also distinguish UNIQUE from REPLACE
and check that index traversal restarts on each table row.

The iterative controls cover 24 admitted images and six refusals.
They compare 560 ordered observations with the unchanged shell, including
clean and multiple-error pairs at 3/4/5, 29/30/31, 127/128/129 and
257 tables. They check both EXPLAIN vectors, catalog claims and
name/root bindings, mapped index counts and moved roots. Limits include
the default, zero, 99/100/101 on large traces, saturation and unlimited.

A C compiler builds an isolated [test observer](../../../../../tests/formats/sqlite-whole-image/resize.c)
in the temporary directory. It uses the pinned library's benign
allocation hook during read-only schema loading. On table-only images,
another 128 comparisons cover measured allocation sizes, denied attempts
and retries on identical bytes. At four tables the first error changes
from `a.v` to `d.v` when the 240-byte request fails. At five the retry
uses 288 bytes. At 30 tables a failed 1,024-byte request retains 15
buckets. At 31 a successful retry yields 64 buckets with a different
order from an immediate success. This test hook is confined to the
observer process.

### Resizes with multiple indexes

The combined controls use 24 FULL auto-vacuum images at 29/30/31 and
127/128/129 tables. Each size has two competing creation orders and
clean and inconsistent copies. Each of two owners has one ordinary
and one UNIQUE index. Four indexes keep the separate index hash below
its first allocation. The observer checks exact allocation events,
both complete root vectors (including root 1), and ordered SQL rows.
It repeats the checks on unchanged bytes with the first or second
resize denied and, when another table follows, retried.

These controls add 552 shell and 544 library comparisons. The default
path agrees at 29 tables and refuses the other 20 images. On negative
controls the first three issues are count errors. Both profiles report
NULL violations, and full adds four missing entries and one non-unique
entry. Library limits 1, 2, 4, default and the largest signed limit
cover the transition to row diagnostics. The default truncates the
large traces. Clean library controls use 1, default and the largest
signed limit.

For `combined-31-forward-errors.db`, the first count error names
`cu` after immediate success and `av` after denial at 31 entries
and success at 32. Both histories end with 64 buckets and produce
32 quick issues and 37 full issues. Even the final bucket count
together with the bytes cannot determine the first diagnostic.

## A leading view can suppress a root diagnostic

The suite also checks 18 disposable FULL and INCREMENTAL auto-vacuum
images. Each layout has a clean copy, a copy marking index root 4 free
and a copy giving its rightmost child the wrong parent. The child
number comes from the shared assembly's forward edges.

The harness reads the main `IntegrityCk` root vector from `EXPLAIN` for
both unqualified pragmas. These are the measured SQLite 3.54.1 results
for both auto-vacuum modes, with no argument and at limits 0, 1, 2
and 2147483647. Each diagnostic is a single SQL row with the database
heading and a newline. The suite checks the entire string.

| Main root vector | Root mismatch | Child mismatch |
|---|---|---|
| `[6,5,3,4,1]` | Root diagnostic | Right-child diagnostic |
| `[6,5,0,3,4,1]` | Root diagnostic | Right-child diagnostic |
| `[0,6,5,3,4,1]` | `ok` | Right-child diagnostic |

The [pragma generator](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147074)
includes the view's zero root. The [opcode](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L103738)
passes the vector after its count word. The [b-tree checker](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83953)
treats a leading zero as a partial request, skipping
[root map checks](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L84030).
The [right-child check](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83728)
still runs. Increasing the diagnostic limit cannot restore a skipped check.

With the live roots supplied explicitly to `checkOwnership`, all six
clean controls succeed and all twelve mismatches return the expected
typed entry error. This test call cannot produce a `Snapshot`. The
production `run` returns `.error .catalog` on every image with a view,
including the clean ones. Without a view it passes the clean images
and returns the typed map errors on the others. Any future support for
rootless declarations must preserve all live-root obligations separately
from SQLite's ordered root vector and diagnostic behavior.

The opt-in [rootless catalog API](../Rootless/README.md) retains these
obligations for explicitly interpreted views and triggers. It also
offers a separate SQLite diagnostic projection. The entry points in
this topic retain their rooted-only contract.
