# Checked catalog interpretation for whole-image integrity

This opt-in bridge produces an `Integrity.Report.Schema` for one
[whole-image snapshot](../WholeImage/README.md). It consumes the existing
[STRICT table binding](../../Schema/LeafCatalog/README.md) and
[secondary index metadata binding](../../Schema/IndexMetadata/README.md).
There is no second traversal, general SQL parser or native command change.

## Consumer API

Names in this table are relative to
`Silmaril.Formats.Sqlite.Integrity.Resolved`. Import
[Defs](Defs.lean) for execution or [Thms](Thms.lean) for proofs.

| Call | Result |
|---|---|
| `bind s observations` | `Except Refusal (Plan s observations)`. Use the snapshot from `WholeImage.read file limits`. The default empty list supports table-only catalogs. |
| `a.schema` | A `Report.Schema` for the catalog that produced plan `a`. Unknown SQL has no interpretation. |
| `a.check p b` | Calls `WholeImage.inspect` on the plan's own snapshot and observes the trace. Only `.ok ⟨[], 0⟩` passes. |
| `run file observations p b limits` | One-shot read, bind and check. Stops distinguish `.checker` from `.binding`. |

Use `.full .unlimited` for a full verdict. Binding success alone
does not check the contents of a table or index. The exported schema
is a function and does not carry the snapshot index in its type.
Keep the plan and use `a.check`, or supply the equality required by
`Plan.check_eq_run`. Bind source and output separately after any rebuild.
A matching pair of passes gives no data-preservation or write guarantee.

## Accepted declarations

- Tables use `Schema.LeafCatalog.bind?` on each original decoded
  catalog row. It checks parsing and exact regeneration of the row.
  The complete packed-file decoder is unnecessary here. Physical
  admission, including mapped and spilled pages, comes from
  `WholeImage.read`. Its rollback, UTF-8 and reader limits still apply.
- Tables are canonically quoted STRICT rowid tables. The resolver
  preserves all six strict types, names, nullable flags and the optional
  INTEGER PRIMARY KEY position. There are no CHECK, generated, default
  or foreign-key clauses in this dialect. General dynamic tables and
  indexed PK declarations are outside the bridge.
- Supply one `Schema.IndexMetadata.Observation` per explicit index.
  Order is immaterial. The catalog fields must reproduce the actual
  index record, including the root and SQL. The resolver checks the
  summary and every ordered term including the implicit rowid locator.
  The owner comes from the same catalog. The bridge then requires an
  ordinary created index with ASC, BINARY, INT/INTEGER key terms and
  exact regeneration of the stored SQL. Repeated terms and UNIQUE
  are supported. The locator stays outside the declared key.
- Every identifier must satisfy the existing identifier grammar.
  The spelling below is exact up to the names, key list and optional
  `UNIQUE`. The stored SQL has no trailing semicolon. A literal
  `ASC` or `COLLATE BINARY` clause is outside this spelling.

```sql
CREATE TABLE "t"("v" INT, "id" INTEGER PRIMARY KEY, "w" INTEGER) STRICT;
CREATE UNIQUE INDEX "tv" ON "t"("v", "w");
```

The `constraints` callback implements representation admission.
WholeImage substitutes the signed rowid in the alias slot. Other
non-NULL values must be readable by `File.LeafCatalog.Column.read?`,
including compact REAL representations. NULL remains available to
the ordinary NOT NULL diagnostic. A type outside this domain returns
`none`. The shared producer currently reports that stop as unsupported
CHECK semantics. It does not render SQLite STRICT datatype failures.
This gate does not convert values into a logical SQL query result.

## Guarantees and limits

- `Plan.catalog` recovers the entire ordered list of decoded page-1
  rows. `Plan.coverage` relates every cell and assembly to its typed
  entry, SQL interpretation, actual root and tree family. For an
  index it also matches the original record to the observation.
  Names, SQL and roots are distinct. `Plan.interpretation_iff`
  excludes additional interpretations.
- `table_columns` and `Plan.table_projection` preserve the alias,
  integer positions, NOT NULL flags, names and representation gate.
  `Plan.index_owner` binds the owner row, root, column descriptors
  and table definition to a table entry in the same plan.
  `Index.projection` preserves term order, uniqueness, rendered SQL
  and the resolver's complete re-description of the observation.
- `Plan.supplied` accounts for the entire input multiset.
  `Plan.index_records` and `reject_records` rule out missing,
  duplicated, extra or changed catalog records. Malformed metadata
  and noncanonical SQL have distinct refusals.
- Given `WholeImage.read file limits = .ok s`, `Plan.check_eq_run`
  equates checking the plan with `WholeImage.run a.schema file p b limits`
  for every profile and budget, including stops. `Plan.check_pass_iff`
  requires inspection of exactly that snapshot and the selected
  independent logical predicate. `pass_iff`, `binding_stop` and
  `read_stop` describe the composed operation. The whole-image
  projection and budget laws apply with the bound schema fixed.

The evidence is relative to the shared readers and the two resolvers.
Exact regeneration checks the stated spelling and metadata. It does
not authenticate a PRAGMA transcript or prove equivalence with
SQLite's parser. Observations with identical relevant fields are
indistinguishable. The caller supplies an immutable, sidecar-free
snapshot and takes observations from that snapshot. A binding proves
no property of an unrelated byte string.

`Plan.check` uses the default [WholeImage table order](../WholeImage/TableOrder.lean).
For 4–29 rooted tables the catalog must satisfy the first-resize profile,
including ordinary names and indexes following their owners. Diagnostic
order assumes a fresh schema and successful allocation at the first
resize. The default refuses 30 or more tables. The checker also checks
row shape, strict key order, counts and full index correspondence.
Rootless objects, automatic indexes, other collations, expressions,
partial indexes and WITHOUT ROWID are excluded here. FK checking,
`Integrated.FullSpec` and all native VACUUM gates remain separate.

## Verification

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.Resolved.Thms sqlite-resolved-regression
python3 -I tests/formats/sqlite-resolved/check.py
make check CHECK_TARGETS='sqlite-resolved-regression +Silmaril.Formats.Sqlite.Integrity.Resolved.Thms +Silmaril.Formats.Sqlite.Schema.LeafCatalog.Checks +Silmaril.Formats.Sqlite.Schema.IndexMetadata.Checks sqlite-whole-image-regression sqlite-reports-regression sqlite_vacuum_lean'
```

The [suite](../../../../../tests/formats/sqlite-resolved/check.py)
checks both ELF hashes, the [SQLite 3.54.1 source ID](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76)
and [19 fixture hashes](../../../../../tests/formats/sqlite-resolved/fixtures.sha256).
It compares projected bindings with catalog and PRAGMA fields, then
checks exact SQL rows on eight admitted images. Limits 0 through 3
and 2147483647 cover the known finite totals. Separate controls check
refusals, including stale roots after stock VACUUM INTO, conflicting
metadata, unsupported SQL, STRICT type failure and resource exhaustion.
These comparisons do not establish universal diagnostic parity.
