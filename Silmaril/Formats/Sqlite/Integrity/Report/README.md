# Ordered SQLite integrity reports

[Report.run](Run.lean) takes a trusted schema interpretation, a closed
main-database image, a profile and a request. It returns a view of the
diagnostics or a typed stop. `unlimited` returns the complete full trace.
Both are pure Lean functions. The older first-failure APIs, including
`Integrity.check`, `checkFile` and `Integrated.check`, retain their contracts.

## Running the slice

Run these commands from the project root on Linux with the pinned Lean toolchain and Python 3.

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.Report.Thms sqlite-reports-regression
python3 -I tests/formats/sqlite-reports/check.py
make check CHECK_TARGETS='sqlite-reports-regression +Silmaril.Formats.Sqlite.Integrity.Report.Thms'
.lake/build/bin/sqlite-reports-regression Silmaril/Formats/Sqlite/Integrity/Fixtures/data/valid.db quick_check default 1 @q all
```

The [native regression driver](../../../../../tests/formats/sqlite-reports/SqliteReports.lean)
accepts `quick_check` or `integrity_check` and emits one JSON result per
request. Its DDL whitelist is specific to the tests. Library callers supply
`Schema.interp`, column names and the semantics of CHECK constraints.
The default constraint function assumes the schema has none. Unknown SQL
must return `none`. A CHECK callback returns `some true` for SQL true or
NULL, `some false` for failure and `none` when it cannot decide.

## Observation and proof boundary

[Defs](Defs.lean) defines atomic issues, including one-based row **ordinals**
where applicable. On success, `run` first projects the trace to the mode,
then takes at most the effective number of issues. `View.rows` renders the
SQL observations. A clean result gives one `ok` row. The exact total,
truncation flag and ordinals on otherwise identical messages carry information
beyond the SQL interface. A stop has no SQL success row.

[Thms](Thms.lean) exports the following laws in
`Silmaril.Formats.Sqlite.Integrity.Report`.

| Question | Law and direction |
|---|---|
| Which result is stronger? | `strong.Refines weak` means equal totals and a weak issue list that is a prefix of the strong list. `refl`, `trans` and `antisymm` make this a partial order. |
| Can the cap change the verdict? | At fixed mode and scope, `larger_refines`, `recap`, `unlimited_refines`, `saturates` and `truncated_iff` describe the exact cut. `visible_empty_iff` and `passed_iff` give the same acceptance criterion at every effective limit. |
| What does unlimited full determine? | `recover` reconstructs the **entire result** of either mode at any budget, preserving stops, for the same scope and resource allowance. `quick_sublist` removes full-only issues before capping. `full_pass_implies_quick` allows different budgets. |
| What does a pass establish? | `Spec` requires a successful complete scan and no applicable issues. For whole-file checks, `whole_sound` implies the existing decoded `Profile.Spec` on a realizing database or the existing `Integrated.Spec` on the bytes. `missing_iff` relates a per-row diagnostic to key absence. |
| What if resources run out? | `passed_with_allowance` requires both sufficient bytes and `Spec`. `exhausted`, `enough` and `stop_ne_pass` separate resource refusal from validity. |

The whole-file implication uses a runtime audit of prospective passes by the
verified older checkers. It is one-way. Extra CHECK failures and stricter
admission are possible. There is no whole-file conclusion from a table pass.
These are Lean laws. Correspondence to SQLite's execution is differential
evidence on finite cases.

### Why the orders differ

* In `mixed`, full emits `row 1 missing from index ix` then
  `CHECK constraint failed in m`. Quick emits only the second issue.
  Filtering the first full issue would lose the quick failure.
  `only-missing` has the same full view at limit 1, including total 2,
  but quick passes. See `quick_not_prefix` and `limited_full_loses_quick`.
* In `unique`, quick passes and full finds two duplicate successors.
  See `quick_clean_full_dirty`. Quick success does not establish full success.
* In `shared`, increasing the cap from 1 to 2 extends the **contents** of
  the first SQL row. Even within one mode, rendered rows need not form a
  list prefix. The ownership issues do.
* Raw limit 0 means 100. Increasing 0 to 1 can shorten a report.
  See `raw_zero_not_le_one`.

### Finite work

Both modes deliberately compute a complete trace. The limit controls output
and provides no runtime bound. The decoder checks `PageCountGuard`, the
existing rowid walker bounds depth by `Tree.maxLevels`, and the producer
folds finite lists of claims, rows, columns and index entries. For a table
with R rows, C columns and I indexes there are at most I count issues and
R × (C + 1 + I) row issues. `indexIssues_bound` proves the per-row,
per-index bound and its erasure in quick. Ownership uses the existing
bounded scan. Index search is linear in entries per lookup. There is no
repeated cap doubling or assumption that a large sentinel means completion.
All functions are total for finite inputs and total schema callbacks.

`maxBytes` is an optional preflight bound on the already supplied byte
array. It does not meter VM instructions, allocation or elapsed time.
A reader refusal, including a depth refusal, stays unsupported. This design
does not reproduce early halt before a later unsupported operation.

## Pinned behavior

[SQLite 3.54.1](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76)
is vendored as [sqlite3.c](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c),
SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`.
The line numbers below refer to this artifact. See also SQLite's
[integrity_check](https://sqlite.org/pragma.html#pragma_integrity_check)
and [quick_check](https://sqlite.org/pragma.html#pragma_quick_check) documentation.

| Behavior | Source and scope |
|---|---|
| Default and explicit count | 146988–147052, 38145–38195, 145779–145782, 184967–184968, 185693–185705. Omitted or zero gives 100. The SQL parser separates the unary sign. `-2` and `+2` therefore both give 2. `integer?` accepts decimal and hex integer tokens through magnitude 2147483647. Larger magnitudes fall back to name lookup, including `-2147483648`. A leading minus survives lookup. A leading plus is dropped. |
| Table lookup | Quoted numeric strings are names. Unqualified missing names and index names produce a preparation error. A table argument uses the default cap. Lean also permits a combined table and budget as an extension. Float tokens, tokenization, qualified names and attached/temp databases are outside the adapter. |
| Root selection | 145716–145723, 147059–147094, 83953–83958, 84044–84066. Whole checks include the schema, tables and indexes and sweep unused pages. Partial checks visit just the selected roots, omit the sweep and check the freelist only for schema root 1. Cross-table reuse can disappear. Both modes check ownership. |
| Counting and grouping | 83393–83417, 103717–103754, 145701–145706, 147101–147139. Individual b-tree errors consume the budget and share one newline-delimited database row. Non-partial index count errors follow in **both** modes. |
| Order | 39145–39173, 39332–39338, 131347, 148816. Fresh small schemas load in rowid order and prepend tables and explicit indexes. The producer uses reverse order for each list. Whole checks refuse four or more user tables because the schema hash can rehash. Within a table, visit rows in cursor order, columns in declaration order, then CHECK, then indexes. |
| Coverage | 83713–83894, 147203–147477. Both check rowid order, column constraints and enabled CHECK. Full adds WITHOUT ROWID primary-key order, index lookup, rowid suffix, non-BINARY consistency and UNIQUE successor checks. Nullable NULL keys are exempt. Neither pragma checks foreign keys. |
| Connection mode | 128750–128780, 147356–147377. Read-only schema loading omits CHECK expressions. The reference connection is newly opened writable with checks enabled. |

## Coverage and gaps

The [suite](../../../../../tests/formats/sqlite-reports/check.py) verifies the
vendored ELF shell and shared library against the architecture's SHA256SUMS
and checks the source ID. It compares ordered SQL strings **including row
boundaries, embedded newlines and duplicates**. For missing tables it checks
exit 1 and empty stdout, removing only the shell's location prefix and final
newline from stderr. Unlimited is compared with the largest SQLite count on
fixtures whose independently specified totals are smaller. SQLite has no
unlimited pragma. The extra metadata is checked separately.

The suite checks both modes at every positive cap through one past each
fixture's total, signed/hex/boundary tokens, default, table and schema
filters, and unlimited. It uses ordinary SQL, disabled CHECK during fixture
creation and targeted schema updates on disposable copies. Cases include
105 errors, multi-page rowid tables, two indexes, missing entries, repeated
UNIQUE keys, nullable keys, NOT NULL, shared roots, unused pages and a
foreign-key-only violation.

The indexed reader requires leaf-only rowid tables, ascending integer/NULL
keys, exact entry shape and ordered indexes. The multi-page reader accepts
unindexed rowid tables. Both require the existing physical and logical
admission checks even for a partial request. Secondary index order is a
precondition for list search. The unordered control shows quick passing in
SQLite while full seeks miss entries that are physically present. Lean
refuses both. Unsupported includes structural failures without a faithful
message, shared-subtree or indexed ownership errors, freelists, pointer
maps, freeblocks, overflow, WAL and recovery, general DDL, STRICT, partial
or expression indexes, virtual tables and WITHOUT ROWID. Unsupported gives
no SQLite verdict.

The next reader adapter can supply table rows, ordered index entries and
tree/overflow/freelist claims from the shared readers. It must preserve
root traversal context and repeated-reference counts before widening the
ownership formatter. A general shell adapter must supply trustworthy
column names, constraints and snapshot admission. No VACUUM caller or
operation result type changes here.
