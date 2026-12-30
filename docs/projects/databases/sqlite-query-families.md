# SQLite query families

For [`SELECT 12+(3+4);`](../../../tests/semantics/sqlite-query-families/Regression.lean#L59-L63),
Lean proves that the existing evaluator returns the INTEGER 19 given the
[tree of values](../../../Silmaril/Semantics/SQLite/Relational/Addition/Thms.lean#L22-L26).
The new [`selectOne`](../../../Silmaril/Semantics/SQLite/Relational/Addition/Defs.lean#L31-L36)
puts that value in one row with one cell by definition. The proof starts
after parsing.

This guide compares eight workloads for [issue #9466](https://github.com/hiloopai/silmaril-lean/issues/9466).
A family fixes the query shape and assumptions and lets the data vary.
For example, changing 7 to 8 in a filter changes the answer. Adding an
index can change the search while leaving the answer alone. See the
[filter cases](../../../tests/semantics/sqlite-query-families/plans.sql#L54-L99).

The original [coverage matrix](sqlite-query-coverage.md) predates the models behind
two entries here, [two-table queries](sqlite-query-coverage.md#L54) in
[`SelectWhere.evalSelect2`](../../../Silmaril/Semantics/SQLite/Relational/SelectWhere/Defs.lean#L430-L437)
and [arithmetic expressions](sqlite-query-coverage.md#L66) in
[`Substitution.Expr.evalWith`](../../../Silmaril/Semantics/SQLite/Relational/Substitution/Defs.lean#L345-L381).

## Reproduce the comparisons

Run from the repository root on x86-64 Linux with the pinned
[Lean toolchain](../../../lean-toolchain#L1). The [build record](../../../corpus/variants/sqlite/3.54.1/default/x86_64/O2/build.json#L3-L29)
and [binary hashes](../../../corpus/variants/sqlite/3.54.1/default/x86_64/O2/unstripped/receipt.json#L29-L50)
identify the SQLite 3.54.1 default O2 pair. The
[runner](../../../tests/semantics/sqlite-query-families/check.py#L25-L79)
preloads that library into its own shell and checks hashes, version, source ID,
compile options and two smoke queries.

```bash
set -euo pipefail
d=tests/semantics/sqlite-query-families
v=corpus/variants/sqlite/3.54.1/default/x86_64/O2/unstripped
(cd "$v" && sha256sum -c SHA256SUMS)
lake build --wfail +Silmaril.Semantics.SQLite.Relational.Addition.Thms \
  +Silmaril.Semantics.SQLite.Relational.Addition.Examples sqlite_lean
lake env lean -DwarningAsError=true "$d/Regression.lean"
lake env lean -DwarningAsError=true "$d/Where.lean"
python3 -I "$d/check.py"
python3 -I "$d/check.py" --tables
python3 -I "$d/check.py" --examples
```

The default compares [addition SQL](../../../tests/semantics/sqlite-query-families/addition.sql#L1-L56)
with [expected values](../../../tests/semantics/sqlite-query-families/addition.expected#L1-L14)
and handwritten Lean trees. Review the correspondence by eye. Use `--sqlite-only`
for just the SQLite side of addition. `--tables` runs the filters and writes.
`--examples` checks `families.sql` and `plans.sql` against a record of what the
pinned SQLite build printed. It does not test Lean. The
[checks](../../../tests/semantics/sqlite-query-families/examples.py#L48-L162)
compare the SQL, [typed results and change counts](../../../tests/semantics/sqlite-query-families/families.expected#L1-L42),
errors, instruction names and addresses, bracketed operands and query plan details
and parents. Unmarked operands and exact plan IDs may vary. Add `--mutation-control`
to the default, `--tables` or `--examples` [command](../../../tests/semantics/sqlite-query-families/check.py#L251-L301)
to check that it rejects deliberately incorrect examples.

All SQLite page and line references below use the HTML source in the
[3.54.1 documentation archive](https://sqlite.org/2026/sqlite-doc-3540100.zip)
(SHA-256 `e9f634ac28a4c7b48f5c389e4b08c039654ec1487512092b330ccfcfdc0816e0`).
C lines refer to the [3.54.1 amalgamation](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip)
identified in the build record above. Exact plans, diagnostics and counts
are observations of the specified runs.

## Where the evidence starts

* **A tree of typed values.** [BoundedSum](../../../Silmaril/Semantics/SQLite/Relational/Addition/Defs.lean#L20-L29)
  permits only INTEGER leaves and addition. Every leaf and every sum must be
  in 0…9223372036854775807. The value is defined using mathematical integers.
  [Substitution](../../../Silmaril/Semantics/SQLite/Relational/Substitution/Defs.lean#L83-L115)
  already has arithmetic trees and [recursive evaluation](../../../Silmaril/Semantics/SQLite/Relational/Substitution/Defs.lean#L345-L381).
  Its SELECT requires a table and projects names. The **new**
  [`selectOne`](../../../Silmaril/Semantics/SQLite/Relational/Addition/Defs.lean#L31-L36)
  evaluates on an empty row and returns one cell on success. SQLite uses one
  zero-column input row when FROM is absent (`lang_select.html` 11101–11103,
  11276–11286).
* **Proof.** [Induction on the tree](../../../Silmaril/Proofs/Semantics/SQLite/Relational/Addition/Laws.lean#L11-L39)
  shows that evaluation succeeds in every row environment and always gives
  the same INTEGER, equal to the mathematical sum when converted to `Int`.
  This covers arbitrary finite nesting. It excludes overflow, negative leaves,
  other operators, SQL parsing, literal spelling and result labels. [S01–S04](../../../tests/semantics/sqlite-query-families/addition.sql#L42-L56)
  check spellings on SQLite alone.
* **SQL text and resolved rows.** SQLite receives SQL. The Lean
  [filter adapter](../../../tests/semantics/sqlite-query-families/Where.lean#L20-L71)
  receives a hand-built snapshot. Its column names come from the requested
  projection ([`projectRow`](../../../Silmaril/Semantics/SQLite/Relational/Substitution/Defs.lean#L407-L424)).
  The two insert/read tests feed SQL to both shells. The
  [Lean session](sqlite-shell.md#L129-L149) applies operations directly to a
  logical store. Its [key-only WHERE](sqlite-shell.md#L74-L77) rejects `k=7`
  on this schema. Only SQLite gets the indexed variant.
* **VM and binary.** The rows below record runs of the pinned binaries.
  `EXPLAIN` lists planned virtual machine instructions and `EXPLAIN QUERY PLAN`
  describes access paths. Neither records actual instruction visits. No theorem
  here establishes compilation, VM execution or binary correctness
  (`lang_explain.html` 348–365, `eqp.html` 168–181, 210–223).

**The boundary matters.** [A09 and A10](../../../tests/semantics/sqlite-query-families/addition.sql#L33-L40)
add 1 to 9223372036854775806 and 9223372036854775807. Both sides reach the
[maximum INTEGER](../../../tests/semantics/sqlite-query-families/addition.expected#L9-L10) in A09. For A10 the shell displays REAL `9.2233720368547758e+18`
and the equality probe confirms 2⁶³. The
[existing expression operation](../../../Silmaril/Semantics/SQLite/Relational/Substitution/Defs.lean#L322-L327)
wraps to INTEGER −9223372036854775808. A separate two-operand
[`Number.add?`](../../../Silmaril/Prelude/SQLite/Number/Defs.lean#L39-L47)
check gives REAL 2⁶³. See the [checked Lean values](../../../Silmaril/Semantics/SQLite/Relational/Addition/Examples.lean#L48-L74),
`lang_expr.html` 2564–2567 and `sqlite3.c` 98245–98250, 98274–98278, 98303–98304.

## Eight families

Use a fresh `:memory:` connection for each case and keep it throughout that
case (`inmemorydb.html` 138–143). For the standard read setup use the first
two statements below. For an empty table use only the first. The join also
needs the last two. Vary the small integer keys, allow NULL in `k` and keep
IDs unique except for the deliberate error ([fixtures](../../../tests/semantics/sqlite-query-families/families.sql#L7-L32),
`stricttables.html` 161–181, 216–217).

```sql
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
INSERT INTO t VALUES(1,7),(2,7),(3,9);
CREATE TABLE u(k INT) STRICT;
INSERT INTO u VALUES(7),(7);
```

Numbers denote INTEGER cells unless marked REAL. `[7,7]` means two rows,
`[(1,7)]` one row with two cells, and `[]` no rows. Compare whole rows,
including repeated copies. Check sequence when ORDER BY fixes the
observable order. See `lang_corefunc.html` 723–725 and `lang_select.html`
11427–11434, 15911–15915, 15924–15938.

**Size** counts setup + workload statements / tables / operators for the
linked representative. Count each `+`, `=`, IS, COLLATE, WHERE, JOIN, `count(*)`,
GROUP BY, DISTINCT, ORDER BY and LIMIT once per occurrence. Exclude diagnostic
reads and probes. **Lines** gives new source lines / new lines after also
excluding earlier setups, in table order. This [one-off measurement](#how-the-line-counts-work)
used a separate GCC 16.2.0 coverage build. The [pinned binaries](../../../corpus/variants/sqlite/3.54.1/default/x86_64/O2/unstripped/receipt.json#L10-L12)
use Debian GCC 14.2.0. This pull request cannot reproduce the counts.

| # | Representative and variation | Observed answer or boundary | Size and proof difficulty | Added behavior and Lean starting point | Lines |
|---|---|---|---|---|---|
| 1 | [`SELECT 1+1;`](../../../tests/semantics/sqlite-query-families/addition.sql#L1-L40), vary values and nesting | `[2]`, overflow gives REAL | 0 + 1 / 0 / 1 · bound every sum | Exact scalar, proved above | 3778 / 3778 |
| 2 | [`SELECT id FROM t WHERE k=7;`](../../../tests/semantics/sqlite-query-families/where.sql#L1-L10), vary predicate and projection | 8 gives `[]`, 9 gives `[3]`, 7 gives `[1,2]`. Projecting k gives `[7,7]` | 2 + 1 / 1 / 2 · preserve copies | Zero to many rows on a [snapshot](../../../Silmaril/Semantics/SQLite/Relational/Substitution/Defs.lean#L394-L424) | 436 / 436 |
| 3 | [Insert (1,7) then read](../../../tests/semantics/sqlite-query-families/insert-read.sql#L1-L5) on empty t | `[7]` even after a [rejected duplicate](../../../tests/semantics/sqlite-query-families/insert-read-error.sql#L1-L7) | 1 + 2 / 1 / 2 · preserve state on failure | Write visibility in the [session](sqlite-shell.md#L129-L149) | 402 / 129 |
| 4 | [`SELECT t.id FROM t JOIN u ON t.k=u.k;`](../../../tests/semantics/sqlite-query-families/families.sql#L7-L32), vary both sides | `[1,1,2,2]`, empty side gives `[]` | 4 + 1 / 2 / 2 · count matching pairs | Two inputs in [`evalSelect2`](../../../Silmaril/Semantics/SQLite/Relational/SelectWhere/Defs.lean#L430-L437) | 716 / 609 |
| 5 | [`SELECT count(*) FROM t;`](../../../tests/semantics/sqlite-query-families/families.sql#L34-L50), also group by k | `[3]` or `[(7,2),(9,1)]`. Empty input gives `[0]` or `[]` | 2 + 1 / 1 / 1 or 2 · group NULLs | Reduce rows to counts, absent from the [session grammar](sqlite-shell.md#L24-L38) | 923 / 695 |
| 6 | [`SELECT DISTINCT k FROM t ORDER BY k LIMIT 2;`](../../../tests/semantics/sqlite-query-families/families.sql#L52-L78), test each clause separately | `[7,9]`, without DISTINCT `[7,7]`, limit zero `[]` | 2 + 1 / 1 / 3 · order before cutting off | ORDER BY and LIMIT need [ordered results](../../../Silmaril/Semantics/SQLite/Relational/SelectWhere/Defs.lean#L451-L455) | 188 / 169 |
| 7 | [`SELECT id FROM t WHERE k='7';`](../../../tests/semantics/sqlite-query-families/families.sql#L80-L103), also unary plus, NULL and text | `[1,2]`, but `+k='7'` gives `[]`. ASCII a and A compare equal under NOCASE | 2 + 1 / 1 / 2 · operand affinity | Conversions and collation exceed the [checked equality profile](../../../Silmaril/Semantics/SQLite/Relational/SelectWhere/Defs.lean#L169-L180) | 277 / 147 |
| 8 | [BEGIN, insert, read, ROLLBACK, read](../../../tests/semantics/sqlite-query-families/families.sql#L105-L124), empty or populated t | Only the middle read sees the new row. All old rows survive | 1 + 5 / 1 / 0 · distinguish pending and committed rows | Undo a write using [`rollback_active`](../../../Silmaril/Machine/SQLite/Session/Savepoint/Thms.lean#L49-L51) | 198 / 198 |

The join tests each pair (`lang_select.html` 11123–11135, 11145–11148).
For counts, compare `lang_aggfunc.html` 2477–2481 and `lang_select.html`
11297–11311, 11333–11337. Unary plus preserves a value but removes column
affinity (`lang_expr.html` 2543–2545, `datatype3.html` 471–482, 606–608,
627–648). For ASCII folding see `datatype3.html` 788–797 and 829–832.
For the three reads around rollback see `isolation.html` 284–287 and
`lang_savepoint.html` 314–315.

## What changed in the plans

The [31 cases](../../../tests/semantics/sqlite-query-families/plans.sql#L1-L372)
pair plans with execution. Compare the [answers](../../../tests/semantics/sqlite-query-families/families.expected#L7-L42)
with the linked instruction lists. The observations below are specific to this
build and data. SQLite warns that plan output can change (`lang_explain.html`
348–365, `eqp.html` 141–151).

| Row | Observed contrast |
|---|---|
| [1](../../../tests/semantics/sqlite-query-families/plans.expected#L4-L7) | Adding introduces `Add`. A09 and A10 have the same seven instruction names. The first operand of `Int64` changes from −2 to −1 and the result type changes. |
| [2](../../../tests/semantics/sqlite-query-families/plans.expected#L22-L26) | For `k=7`, a scan becomes a covering index search with `SeekGE`. Both return IDs 1 and 2. A primary key lookup uses `SeekRowid`. |
| [3](../../../tests/semantics/sqlite-query-families/plans.expected#L28-L29) | Both inserts list `OpenWrite`, `NotExists` and `Insert`. Only the first write succeeds. On this build `EXPLAIN INSERT` itself reset `changes()` to zero. The [table test](../../../tests/semantics/sqlite-query-families/tables.py#L69-L83) checks 1 then 0 without EXPLAIN (`lang_corefunc.html` 268–273). |
| [4](../../../tests/semantics/sqlite-query-families/plans.expected#L32) | SQLite scans t, builds a Bloom filter and searches an automatic covering index on u. Two matching rows on either side give four pairs. |
| [5](../../../tests/semantics/sqlite-query-families/plans.expected#L33-L34) | A total uses `Count`. Grouping uses a temporary B-tree, `SorterOpen` and aggregate steps. |
| [6](../../../tests/semantics/sqlite-query-families/plans.expected#L35-L43) | DISTINCT alone uses a temporary B-tree. Ascending and descending ID scans use `Rewind/Next` and `Last/Prev`. |
| [7](../../../tests/semantics/sqlite-query-families/plans.expected#L48-L52) | For the two text literals, `Eq` names `BINARY-8` or `NOCASE-8` and the result changes from 0 to 1. [With an index on k](../../../tests/semantics/sqlite-query-families/plans.expected#L55-L56), `k='7'` uses a search and `+k='7'` still scans. |
| [8](../../../tests/semantics/sqlite-query-families/plans.expected#L53-L54) | BEGIN and ROLLBACK list `AutoCommit` with first two operands 0,0 and 1,1 respectively. |

## How the line counts work

This one-off measurement used GCC 16.2.0 with coverage enabled, separate
from the [pinned Debian GCC 14.2.0 build](../../../corpus/variants/sqlite/3.54.1/default/x86_64/O2/unstripped/receipt.json#L10-L12).
The scripts and reports needed to reproduce the counts are outside this pull request.
We used `.open :memory:` (`cli.html` 396) and continued after the duplicate insert
(`cli.html` 363). In both runs `gcov` recorded 6,918 distinct lines of `sqlite3.c`
after subtracting startup and each workload’s setup. We removed earlier families’
lines for the first figure and their setups too for the second. That leaves
129 of the 402 write lines. A hit means code ran (`testing.html` 714–720, 733–739).
We assess correctness and proof effort separately.

## Three next proofs

These are proposals. For each block start a new shell with the `v` above
and paste the SQL. The expected answers below are observations on that pair.

```bash
LD_PRELOAD="$PWD/$v/libsqlite3.so" "$v/sqlite3" -batch -bail -init /dev/null -echo -quote :memory:
```

### 1. Filter with NULL cases

```sql
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
INSERT INTO t VALUES(1,NULL),(2,7),(3,NULL);
SELECT id FROM t WHERE k=7;
SELECT id FROM t WHERE k=NULL;
SELECT id FROM t WHERE k IS NULL;
```

Additional lines — 492 / 492

Expect `[2]`, `[]` and `[1,3]`. Equality with NULL gives NULL, which WHERE
drops. IS NULL keeps both matching rows (`lang_expr.html` 2576–2597,
`lang_select.html` 11238–11242). Start with a resolved snapshot and prove
which rows survive, including repeated projected values. This adds variable
row counts without writes. For this estimate move [the two NULL predicates](../../../tests/semantics/sqlite-query-families/plans.sql#L285-L297)
and their setups from row 7 to row 2. It includes the indexed case and uses
the ordinary seed for `k=7`. It excludes the duplicate projection. The estimate
covers that whole group of cases.

### 2. Insert then read

```sql
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
INSERT INTO t VALUES(1,7);
SELECT k FROM t WHERE id=1;
```

Additional lines — 402 / 129

Expect `[7]`. Start with an empty logical table and prove that the lookup sees
the new row. Next try to replace it with `(1,9)` using another plain INSERT.
The [failure case](../../../tests/semantics/sqlite-query-families/insert-read-error.sql#L1-L7)
must reject the duplicate and still return 7 (`lang_insert.html` 2897–2906,
`lang_createtable.html` 5947–5952, 6048–6055, `lang_conflict.html` 227–235).
This adds state across statements and an error path before adding transactions.

### 3. ORDER BY with LIMIT

```sql
CREATE TABLE t(id INTEGER PRIMARY KEY, k INT) STRICT;
INSERT INTO t VALUES(3,9),(1,7),(2,7);
SELECT id FROM t ORDER BY id ASC LIMIT 0;
SELECT id FROM t ORDER BY id ASC LIMIT 2;
SELECT id FROM t ORDER BY id ASC LIMIT 5;
SELECT id FROM t ORDER BY id DESC LIMIT 0;
SELECT id FROM t ORDER BY id DESC LIMIT 2;
SELECT id FROM t ORDER BY id DESC LIMIT 5;
```

Additional lines — unmeasured

Expect `[]`, `[1,2]`, `[1,2,3]`, then `[]`, `[3,2]`, `[3,2,1]`. Start with
decoded, increasing unique IDs. Prove the length and the rank of each returned
ID. Cutting to two before reversing would give `[2,1]`. This isolates order
and cutoff on one table (`lang_select.html` 15924–15938, 16003–16012).
The [Lean session SELECT grammar](../../../tools/sqlite-lean/SqliteCreate/Session/Input.lean#L137-L162)
ends after optional ordering ([end check](../../../tools/sqlite-lean/SqliteCreate/Session/Input.lean#L215-L218)).
The measured [combined query](../../../tests/semantics/sqlite-query-families/plans.sql#L238-L240)
uses DISTINCT on k. No measured case covers this prefix or differences after it.

## Later candidates

1. **Inner join** (row 4). Track copies per left ID on two fixed inputs.
   Four rows alone could hide a missing ID.
2. **Rollback** (row 8). Use the existing snapshot result and start with old
   rows, so clearing the whole table would fail.
3. **Counts** (row 5). Totals and groups disagree on the shape of an empty
   result. They add 921 / 680 lines after the first two picks by the method
   above. The write comes first for its error path.
4. **Comparisons** (row 7). Add affinity and text collation after settling
   INTEGER and NULL grouping. Keep DISTINCT (row 6) separate too. It changes
   which two keys survive a cutoff.

See the [later cases](../../../tests/semantics/sqlite-query-families/families.sql#L7-L124)
and [their answers](../../../tests/semantics/sqlite-query-families/families.expected#L24-L39).
Persistence and concurrent connections lie outside this single-connection setup.
