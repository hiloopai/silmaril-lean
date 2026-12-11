# Resolved SQLite schema

Import `Silmaril.Semantics.SQLite.Relational.Schema.Resolved.Thms`.
Names below are in `Silmaril.SQLite.Relational.Resolved`, with D1/D2 types
in the enclosing `Relational` namespace.
[Definitions](Defs.lean) · [Laws](Thms.lean) · [Lean examples](Examples.lean) ·
[SQLite assertions](catalog.sql)

## What the model guarantees

The unit of resolution is one persistent database at one schema revision. Keep the
database identity, decoded source and original DDL alongside the model when
they matter. Four questions have different answers.

1. **Can the syntax be retained?** A parser can retain unbound names,
   invalid declarations or an unresolved view. This API starts *after*
   deciding column positions, key origin, effective COLLATE and sort order.
   `Language` takes expression, query and trigger-step syntax from the
   caller. Defaults have no local column references. Local expressions use
   `Fin width`, trigger expressions use `TriggerRef`. These types constrain
   references carried through the parameters. The AST provider must rule
   out other ways to introduce unbound names or bind parameters.
2. **Is the resolved structure well-formed?** `Schema.WF` checks namespaces,
   roles, tables and outputs. `Table.WF` uses the inductive `Layout.Valid`
   and `Source.Ranked`. `Table.WF.wellFounded` proves well-foundedness of
   `Table.depends` for the reads reported by `Language.inputs`. The adapter
   must cover every read and supply the expanded `Language.arity`. Assume
   decoded, dequoted, NUL-free identifiers. `nameKey` folds ASCII only.
   These proofs give structural guarantees. They do not certify SQLite
   acceptance, validity of a file, or successful preparation of every object.
3. **Can an operation run?** Require an admitted evaluator and inputs for
   that operation. The examples evaluate one generated expression with
   `SelectWhere.checkedReferenceProfile`. A schema proof supplies neither
   comparisons nor a VM program.
4. **What is opaque?** A module name, its argument spans, or a named function
   or collation can survive without an implementation. `VirtualTable.columns
   = none` records unavailable metadata. An unknown expression with unknown
   reads must stay unresolved or get a conservative read set. Never infer
   determinism, an empty read set, BINARY comparison, or corruption from
   missing extension support.

The [generated-column profile](../Generated/README.md) derives the scalar
reads from `SelectWhere.Expr` and proves their exactness. Other languages
need their own read coverage evidence.

The [single-table view profile](../ViewOutput/README.md) checks the source
and its ordered column names, derives view outputs from SELECT projections
and gives INSTEAD OF triggers a target with that output width.

The [trigger binding profile](../TriggerBinding/README.md) checks OLD/NEW
reads in WHEN and scalar SELECT steps. It retains unmatched UPDATE OF names
and characterizes overlap with named SET targets.

## Coverage against SQLite 3.54.1

Reference build [3540100](../../../../../../corpus/sqlite/releases.toml),
[source and documentation pins](../../../../../../docs/projects/databases/sqlite-coverage-3-54-1.md#authorities).
The [amalgamation](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
has SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`.
Line numbers below refer to that file. The profile uses modern schema format 4.

| SQLite surface | Representation and structural guarantee | Further obligations / exclusions |
|---|---|---|
| [Dynamic and STRICT](https://sqlite.org/stricttables.html), 129547 | `Table.mode` indexes D2 `Column Affinity mode`. `TypeValid` checks the ordinary affinity cache. STRICT has six types, including distinct INT and INTEGER. | Use `DeclaredColumnType.resolve` on the parsed name. Arbitrary spelling, type conversion and stored values are separate. |
| [Rowid](https://sqlite.org/lang_createtable.html#rowid), 128677 | `Layout.rowid` with optional indexed PK, or `.alias` with ordinary or AUTOINCREMENT allocation. `Table.WF.aliasInteger` requires a supplied INTEGER. | Resolve shadowing of rowid/oid/_rowid_. Inline INTEGER PRIMARY KEY DESC gets an index. Table-level PRIMARY KEY(i DESC) on INTEGER aliases the rowid. Hidden rowid is outside the column vector. |
| [WITHOUT ROWID](https://sqlite.org/withoutrowid.html), 129219 | `.withoutRowid` requires a nonempty supplied PK. `Table.withoutRowidEntries` counts one table row plus secondary indexes. The table root is an index tree. | Resolve redundant PK terms. Physical PK-first order, auxiliary fields and comparison require a storage adapter. |
| [Generated columns](https://sqlite.org/gencol.html), 128819 | `Source.supplied` alone permits DEFAULT. `.generated` reuses VIRTUAL/STORED. At least one supplied column, no generated PK, no dependency cycle, forward references allowed. | Check same-row deterministic scalar expressions, no subquery, aggregate, window, table-valued function or bare rowid. A named alias is available. The column declaration determines affinity and collation. Only STORED takes a generated record slot. |
| [Indexes](https://sqlite.org/lang_createindex.html), 130802 | `CreatedIndex` has uniqueness, optional predicate and nonempty ordered column/expression terms. `ConstraintIndex` has column terms only. `Index` distinguishes created, PK and UNIQUE origins. | Admit [expression](https://sqlite.org/expridx.html) and [partial](https://sqlite.org/partialindex.html) syntax separately. Resolve inherited/overridden collations and legacy DESC behavior. Slot assignment and coalescing are inputs. Transient planner indexes are outside the catalog. |
| [Views](https://sqlite.org/lang_createview.html), 129851, 130071 | `View.WF` checks the resolved output width and names. `OutputNames` records declared or inferred names. `OutputAffinity` distinguishes absent, known and indeterminate. | “Generated view” can mean tool-emitted CREATE VIEW or computed SELECT output. SQLite has no GENERATED or STORED view kind. Derived names can change. Star expansion, disambiguation, circular views and origin inference belong to resolution. |
| [Triggers](https://sqlite.org/lang_createtrigger.html), 158982 | `Target` admits BEFORE/AFTER on tables and INSTEAD OF on views. `Image` admits only NEW for INSERT, OLD for DELETE, both for UPDATE. WHEN and nonempty ordered body, separate name space. | Unknown UPDATE OF names may be silently ignored. Body restrictions, implicit rowid, recursive firing, TEMP cross-database targets and connection-specific shadow protections are outside the profile. |
| [Virtual and shadow tables](https://sqlite.org/vtab.html), 129380, 163053 | `VirtualTable` retains module, arguments and optional visible/hidden columns. `Role.shadow` points to a virtual owner by position. A shadow has its own ordinary table layout. | Ownership needs module evidence such as xShadowName. No suffix heuristic, callback implementation, module key policy or catalog row for an eponymous-only module. |
| [Schema table](https://sqlite.org/schematab.html) and [internal objects](https://sqlite.org/fileformat2.html#internal_schema_objects) | `Schema.entries` derives type, name, tbl_name and expected tree family. `EntryKind.fieldsFit` checks root/SQL shape. Page 1 is implicit. `Internal` names sequence, stat1, optional stat4 and other reserved tables. | Tree roots exceed 1. Views, triggers and virtuals allow 0 or NULL. Only constraint indexes expect NULL SQL. Validate page numbers, uniqueness, DDL agreement, reserved slots and internal contents separately. |

## Keys and NULL

For `t : Table L`, use these interfaces before erasing comparison metadata.

```lean
t.column              : Fin t.width → Column Affinity t.mode
t.primaryKey?         : Option (ColumnKey t.width)
t.indexes             : List (Index L t.width)
Index.uniqueColumnKey? : Index L n → Option (ColumnKey n)
ColumnKey.positions   : ColumnKey n → Key (Fin n)
```

`ColumnKey n` is `Key (Ordered (Fin n))`. Membership in `t.indexes` ties
a secondary index to its owner. Equal widths alone do not. The indexed
rowid PK appears in both projections. The alias and clustered PK appear
only in `primaryKey?`. An alias uses canonical ascending identity order.
`Table.candidate_unconditional` and `Index.partial_not_candidate` describe
the filter. For explicit [FK parents](https://sqlite.org/foreignkeys.html)
compare effective term collations to `t.collation` under ASCII folding,
check arity, match named columns and compute the permutation. Implicit
references use the PK in order. See `sqlite3FkLocateIndex` at 138024.
FK declarations, parent resolution, actions and timing belong to the FK
layer. No FK validity follows from the candidate filter.

- Ordinary ANY takes NUMERIC affinity. STRICT ANY preserves the input.
  D1 write affinity is bounded. Unsupported conversions differ from SQL
  NULL and datatype errors. Readback of existing records has different rules.
- Explicit NOT NULL, implicit PK non-nullability in STRICT/WITHOUT ROWID,
  and allocation on NULL alias input are separate from type acceptance.
  A dynamic rowid table's indexed PK can admit NULL. The alias slot on disk
  can be NULL while the logical value comes from the integer tree key.
- UNIQUE allows distinct rows with NULL in a key. CHECK accepts NULL.
  A partial index includes only rows for which its predicate is true.
  An FK child with any NULL component needs no parent match. Otherwise
  use parent affinity and collation. SQL value comparison, sort order,
  key equality and byte identity have distinct contracts.

## Reuse and staged adapters

| Layer | Reusable API | Next step |
|---|---|---|
| [Relational schema](../Defs.lean), [catalog](../../Catalog/Defs.lean) and [rows](../../Table/Defs.lean) | D2 `Key`, `Column`, `Generation`, `TableOrganization`, `TriggerEvent`, `TriggerTiming`. `Source.generation`, `Layout.organization` and `Table.indexDecl` project into these APIs. | D2 `TableSchema.inputsSupplied` and `materialize` cover one generation layer. Prove a restricted bridge for direct reads and matching key collations. `IndexDecl` loses origin. `Key` positions alone lose ordering and collation. Keep the resolved declaration alongside either projection. |
| [Expression AST](../../SelectWhere/Defs.lean), [compiler](../../Compiler/Defs.lean), [Lemon](../../../../../Formats/Sqlite/Grammar/Lemon/Defs.lean) | `SelectWhere.Expr Ref`, `SelectN`, `ParserSig`, `CompilerSig`, `pipelineFromAST`. Lemon grammar recognition alone supplies no resolved DDL. | Instantiate `Language` with closed scoped expressions, queries and steps. Prove read coverage, resolve dependencies and classify unsupported forms before building a WF witness. |
| [Shell adapter](../../../../../Machine/SQLite/Compiler/Adapter/Defs.lean), [session](../../../../../../tools/sqlite-lean/SqliteCreate/Session/Database.lean), [immutable reader](../../../../../../tools/sqlite-lean/SqliteCreate/Session/ImmutableSchema.lean) | `shellCompiler`, `SqliteSession.Statement`, `ImmutableSchema.parse`, `Layout.decode`, `LogicalCatalog` have narrower read/write profiles. | Adapt their admitted subset at the driver boundary. Preserve unsupported objects and admit only supported operations. No driver imports here. |
| [Wire records](../../../../../Formats/Sqlite/Record/Defs.lean), [integrity](../../../../../Formats/Sqlite/Integrity/Model/Defs.lean) | `File.Image`, `Record.parse?`, `Parsed.values?`, `Integrity.decode?` and `SchemaRow.ofRecord?`. The latter requires text SQL and an integer root. | Consume the canonical page/tree and record readers. Retain raw bytes and NULL fields before the narrow projection. Pair each resolved entry with its source row and reconcile names, owners, roots and DDL. Avoid silently dropping autoindexes. |
| [Rowid cursor](../../../../../Formats/Sqlite/BTree/Rowid/Defs.lean), [primary index](../../../../../Formats/Sqlite/Integrity/WithoutRowid/PrimaryIndex/Defs.lean), [abstract B-tree](../../../../BTree/Defs.lean) | Rowid separators route to leaves. Index interior records also carry data. `Integrity.expectedEntry` covers integer/NULL terms plus rowid. | Select the tree family via `EntryKind.tree?`. Before proving logical correspondence, derive rowid or PK suffixes, suppressing matching column/collation pairs (`isDupColumn`, 129139). Supply comparator, overflow, ordering and ownership evidence. |
| [Virtual table execution](../../../../../Formats/Sqlite/VirtualTable/Defs.lean) | Bounded read-only integer relations and scan contracts | Require module-specific evidence even when column metadata is known. |

Complementary proposals can supply the next adapters. None is a build dependency.

- The [scoped AST](https://github.com/hiloopai/silmaril-lean/pull/9815)
  parameterizes references, function and collation symbols, and parameters.
  Use `Empty` for parameters and restrict the statement forms admitted as
  trigger steps. Keep database qualification in that layer.
- The [wire page](https://github.com/hiloopai/silmaril-lean/pull/10328)
  and [whole-tree](https://github.com/hiloopai/silmaril-lean/pull/10333)
  models expose `PageView.forget`, assembled entries and ownership claims.
  Preserve spans until the record reader has accounted for overflow.
- The [relational index proposal](https://github.com/hiloopai/silmaril-lean/pull/9847)
  lifts `IndexDecl` through `IndexSpec.ofDecl`. Supply origin and PK metadata
  separately and recheck its locator rules against this SQLite pin.

## Evolution

Bind a resolution to its database and snapshot. Check `File.Header.schemaCookie`
(offset 40) when reusing prepared metadata. Schema format (offset 44) and
application user_version have other roles. A cookie alone cannot establish
identity across files. On DDL, re-resolve the affected keys, expressions,
view outputs, triggers, FK links and shadow ownership. Prove a transport
for surviving positions or discard the old handles, even if widths match.

[ALTER TABLE](https://sqlite.org/lang_altertable.html) can rewrite stored
SQL and reparse dependent objects. ADD COLUMN may leave old records short.
Materialize admitted tail defaults and compute VIRTUAL values without
confusing absent slots with stored NULL. The pin checks for a nonempty
table when adding STORED (121142). DROP, constraint changes, rebuilds and
VACUUM require renewed layout/root and row-validity evidence. This API
describes snapshots. It supplies no migration executor or preservation proof.

## Reproduce

Run at the repository root with the pinned Lean toolchain. The independent
stock-shell fixture prints 24 on success. It checks selected SQLite behavior
without claiming a refinement proof for the Lean model.

```sh
m=Silmaril.Semantics.SQLite.Relational.Schema.Resolved
lake build --wfail +$m.Defs +$m.Thms +$m.Examples
s=corpus/sqlite/upstream/sqlite-amalgamation-3540100
cc -DSQLITE_ENABLE_FTS5 "$s/shell.c" "$s/sqlite3.c" -ldl -lm -lpthread -o /tmp/schema-sqlite
/tmp/schema-sqlite :memory: < Silmaril/Semantics/SQLite/Relational/Schema/Resolved/catalog.sql
```
