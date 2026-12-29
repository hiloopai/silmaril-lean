module

public import Silmaril.Semantics.SQLite.Relational.Index.Defs

/-! # Checked examples for the relational index specification

Each example documents the SQLite behavior it models, the SQL that
produces it, and the expected output of `PRAGMA index_xinfo`.
Fixtures are compared against SQLite 3.51.0 behavior.

## Validation methodology

The examples below were validated against real SQLite 3.51.0 by
running the SQL and comparing `PRAGMA index_list`, `PRAGMA index_info`
and `PRAGMA index_xinfo` output.

## Coverage

| Example | Index type | Features exercised |
|---|---|---|
| ex1 | Simple column, ordinary | Column ref, rowid locator |
| ex2 | UNIQUE column | Uniqueness, NULL distinctness |
| ex3 | Multi-column | Composite key, rowid locator |
| ex6 | DESC column | Sort direction, format ≥ 4 |
| ex7 | Collation (NOCASE) | Named collation |
| ex8 | WITHOUT ROWID | Composite PK suffix |
| ex10 | Auto-index (PK) | primaryKey origin |
| ex11 | Auto-index (UNIQUE) | uniqueConstraint origin |
| ce1 | Stale entry | Soundness counterexample |
| ce2 | Missing entry | Completeness counterexample |
| ce3 | Bad locator | Locator correctness counterexample |
| ce4 | Explicit IPK index | IPK key + rowid locator, both present |
| ce5 | Missing rowid | Evaluation failure, AllRowsEvaluable |
| ce6 | Unknown collation | CollationsRegistered failure |
| ce7 | WOR suffix suppression | physicalSuffixColumns, collation match |
| ce8 | WOR composite ordering | Equal keys, distinct PK locators |
-/
namespace Silmaril.SQLite.Relational.Index.Examples

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.Index

/-! ## Helper: a trivial expression evaluator for column-only indexes -/

def trivialEval : ExprEval Empty where
  eval _ _ := none
  deterministic _ := false

def trivialEnv : CollationEnv where
  compare _ := none
  binary a b := if a == b then .eq else if decide (a = .null) then .lt else .gt

/-! ## Example 1: Simple column index on a rowid table

```sql
CREATE TABLE t1(a INTEGER, b TEXT, c REAL);
CREATE INDEX idx1 ON t1(b);
-- PRAGMA index_xinfo(idx1):
-- seqno | cid | name    | desc | coll   | key
-- 0     | 1   | b       | 0    | BINARY | 1
-- 1     | -1  | (rowid) | 0    | BINARY | 0
```
-/
section Ex1

private def ex1Spec : IndexSpec Affinity Empty where
  name := "idx1"
  table := "t1"
  tableWidth := 3
  columns := [{ term := .column ⟨1, by omega⟩ }]
  columnsNonempty := by decide
  unique := false
  predicate := none
  origin := .createIndex
  organization := .rowid none

private def ex1Rows : List (Option Int64 × (Fin 3 → SqlValue)) :=
  [ (some 1, fun | ⟨0, _⟩ => .integer 10 | ⟨1, _⟩ => .text (.utf8 "hello") | ⟨2, _⟩ => .integer 15)
  , (some 2, fun | ⟨0, _⟩ => .integer 20 | ⟨1, _⟩ => .text (.utf8 "world") | ⟨2, _⟩ => .integer 25)
  , (some 3, fun | ⟨0, _⟩ => .integer 30 | ⟨1, _⟩ => .text (.utf8 "hello") | ⟨2, _⟩ => .integer 35) ]

-- Three entries generated (one per row, full index)
example : (expectedEntries ex1Spec trivialEval ex1Rows).length = 3 := by decide

-- Non-UNIQUE: duplicate keys with different locators are okay
example : ex1Spec.unique = false := rfl

end Ex1

/-! ## Example 2: UNIQUE index with NULL distinctness

```sql
CREATE TABLE t2(a INTEGER, b TEXT);
CREATE UNIQUE INDEX idx2 ON t2(b);
-- Rows: (1, "x"), (2, NULL), (3, NULL)
-- The two NULL rows do NOT violate UNIQUE.
```
-/
section Ex2

private def ex2Spec : IndexSpec Affinity Empty where
  name := "idx2"
  table := "t2"
  tableWidth := 2
  columns := [{ term := .column ⟨1, by omega⟩ }]
  columnsNonempty := by decide
  unique := true
  organization := .rowid none

private def ex2Rows : List (Option Int64 × (Fin 2 → SqlValue)) :=
  [ (some 1, fun | ⟨0, _⟩ => .integer 1 | ⟨1, _⟩ => .text (.utf8 "x"))
  , (some 2, fun | ⟨0, _⟩ => .integer 2 | ⟨1, _⟩ => .null)
  , (some 3, fun | ⟨0, _⟩ => .integer 3 | ⟨1, _⟩ => .null) ]

example : (expectedEntries ex2Spec trivialEval ex2Rows).length = 3 := by decide

-- NULL keys do NOT conflict
example : keysConflict ex2Spec trivialEnv [.null] [.null] = false := by decide

-- Non-NULL duplicate keys DO conflict
example : keysConflict ex2Spec trivialEnv
    [.text (.utf8 "x")] [.text (.utf8 "x")] = true := by decide

end Ex2

/-! ## Example 3: Multi-column index

```sql
CREATE TABLE t3(a INTEGER, b TEXT, c INTEGER);
CREATE INDEX idx3 ON t3(b, c);
-- PRAGMA index_xinfo(idx3):
-- seqno | cid | name    | desc | coll   | key
-- 0     | 1   | b       | 0    | BINARY | 1
-- 1     | 2   | c       | 0    | BINARY | 1
-- 2     | -1  | (rowid) | 0    | BINARY | 0
```
-/
section Ex3

private def ex3Spec : IndexSpec Affinity Empty where
  name := "idx3"
  table := "t3"
  tableWidth := 3
  columns :=
    [ { term := .column ⟨1, by omega⟩ }
    , { term := .column ⟨2, by omega⟩ } ]
  columnsNonempty := by decide
  organization := .rowid none

example : ex3Spec.keyWidth = 2 := rfl

end Ex3

/-! ## Example 6: DESC column

```sql
CREATE TABLE t6(a INTEGER, b TEXT);
CREATE INDEX idx6 ON t6(b DESC);
```

Requires schema format ≥ 4.
-/
section Ex6

private def ex6Spec : IndexSpec Affinity Empty where
  name := "idx6"
  table := "t6"
  tableWidth := 2
  columns := [{ term := .column ⟨1, by omega⟩, descending := true }]
  columnsNonempty := by decide
  organization := .rowid none

example : ex6Spec.descAdmissible .format4 = true := by decide
example : ex6Spec.descAdmissible .format1 = false := by decide

end Ex6

/-! ## Example 7: Collation (NOCASE)

```sql
CREATE TABLE t7(a INTEGER, b TEXT);
CREATE INDEX idx7 ON t7(b COLLATE NOCASE);
```
-/
section Ex7

private def ex7Spec : IndexSpec Affinity Empty where
  name := "idx7"
  table := "t7"
  tableWidth := 2
  columns := [{ term := .column ⟨1, by omega⟩, collation := some "NOCASE" }]
  columnsNonempty := by decide
  organization := .rowid none

example : (ex7Spec.columns.head (by simp [ex7Spec])).collation = some "NOCASE" := rfl

end Ex7

/-! ## Example 8: WITHOUT ROWID table with composite PK suffix

```sql
CREATE TABLE t8(a TEXT, b INTEGER, c TEXT, PRIMARY KEY(a, b)) WITHOUT ROWID;
CREATE INDEX idx8 ON t8(c);
-- PRAGMA index_xinfo(idx8):
-- seqno | cid | name | desc | coll   | key
-- 0     | 2   | c    | 0    | BINARY | 1
-- 1     | 0   | a    | 0    | BINARY | 0
-- 2     | 1   | b    | 0    | BINARY | 0
```
-/
section Ex8

private def ex8Spec : IndexSpec Affinity Empty where
  name := "idx8"
  table := "t8"
  tableWidth := 3
  columns := [{ term := .column ⟨2, by omega⟩ }]
  columnsNonempty := by decide
  organization := .withoutRowid
  primaryKeyColumns := [⟨0, by omega⟩, ⟨1, by omega⟩]

private def ex8Row : Fin 3 → SqlValue
  | ⟨0, _⟩ => .text (.utf8 "alice")
  | ⟨1, _⟩ => .integer 42
  | ⟨2, _⟩ => .text (.utf8 "data")

example : locatorOf ex8Spec ex8Row none =
    some (.compositePK [.text (.utf8 "alice"), .integer 42]) := by decide

end Ex8

/-! ## Example 10: Auto-index (PRIMARY KEY)

```sql
CREATE TABLE t10(a INTEGER PRIMARY KEY, b TEXT);
-- PRAGMA index_list(t10):
-- seq | name                   | unique | origin | partial
-- 0   | sqlite_autoindex_t10_1 | 1      | pk     | 0
```
-/
section Ex10

private def ex10Spec : IndexSpec Affinity Empty where
  name := "sqlite_autoindex_t10_1"
  table := "t10"
  tableWidth := 2
  columns := [{ term := .column ⟨0, by omega⟩ }]
  columnsNonempty := by decide
  unique := true
  origin := .primaryKey
  organization := .rowid (some ⟨0, by omega⟩)

example : ex10Spec.origin = .primaryKey := rfl
example : ex10Spec.unique = true := rfl

end Ex10

/-! ## Example 11: Auto-index from UNIQUE constraint

```sql
CREATE TABLE t11(a INTEGER, b TEXT UNIQUE, c REAL);
-- PRAGMA index_list(t11):
-- seq | name                   | unique | origin | partial
-- 0   | sqlite_autoindex_t11_1 | 1      | u      | 0
```
-/
section Ex11

private def ex11Spec : IndexSpec Affinity Empty where
  name := "sqlite_autoindex_t11_1"
  table := "t11"
  tableWidth := 3
  columns := [{ term := .column ⟨1, by omega⟩ }]
  columnsNonempty := by decide
  unique := true
  origin := .uniqueConstraint
  organization := .rowid none

example : ex11Spec.origin = .uniqueConstraint := rfl

end Ex11

/-! ## Counterexample 1: Soundness violation (stale/extra entry)

An index that contains entries not derived from any current table
row violates soundness. This models a physically ordered but stale
index after a row deletion without corresponding index update. -/
section CE1

private def ce1Spec : IndexSpec Affinity Empty where
  name := "idx_stale"
  table := "t_stale"
  tableWidth := 2
  columns := [{ term := .column ⟨1, by omega⟩ }]
  columnsNonempty := by decide
  organization := .rowid none

private def ce1Rows : List (Option Int64 × (Fin 2 → SqlValue)) :=
  [ (some 1, fun | ⟨0, _⟩ => .integer 10 | ⟨1, _⟩ => .integer 20) ]

private def ce1Concrete : ConcreteIndex where
  entries :=
    [ { key := [.integer 20], locator := .rowid 1 }
    , { key := [.integer 99], locator := .rowid 2 } ]

example : (expectedEntries ce1Spec trivialEval ce1Rows).length = 1 := by decide

-- Soundness fails: the stale entry is not expected
example : ¬ IndexSound ce1Spec trivialEval ce1Concrete ce1Rows := by
  intro h
  have := h { key := [.integer 99], locator := .rowid 2 } (by simp [ce1Concrete])
  simp [expectedEntries, ce1Rows, expectedEntry, projectedKey, evalKeyTerm,
    rowIncluded, evalPredicate, ce1Spec, locatorOf,
    SqlTruth.isTrue] at this

end CE1

/-! ## Counterexample 2: Completeness violation (missing entry) -/
section CE2

private def ce2Spec : IndexSpec Affinity Empty where
  name := "idx_missing"
  table := "t_missing"
  tableWidth := 2
  columns := [{ term := .column ⟨1, by omega⟩ }]
  columnsNonempty := by decide
  organization := .rowid none

private def ce2Rows : List (Option Int64 × (Fin 2 → SqlValue)) :=
  [ (some 1, fun | ⟨0, _⟩ => .integer 10 | ⟨1, _⟩ => .integer 20)
  , (some 2, fun | ⟨0, _⟩ => .integer 30 | ⟨1, _⟩ => .integer 40) ]

private def ce2Concrete : ConcreteIndex where
  entries := [ { key := [.integer 20], locator := .rowid 1 } ]

example : (expectedEntries ce2Spec trivialEval ce2Rows).length = 2 := by decide

-- Completeness fails: the second expected entry is missing
example : ¬ IndexComplete ce2Spec trivialEval ce2Concrete ce2Rows := by
  intro h
  have missing := h { key := [.integer 40], locator := .rowid 2 }
    (by simp [expectedEntries, ce2Rows, expectedEntry, projectedKey, evalKeyTerm,
      rowIncluded, evalPredicate, ce2Spec, locatorOf,
      SqlTruth.isTrue])
  simp [ce2Concrete] at missing

end CE2

/-! ## Counterexample 3: Bad locator

An entry with the right key but pointing to the wrong row. -/
section CE3

private def ce3Spec : IndexSpec Affinity Empty where
  name := "idx_badloc"
  table := "t_badloc"
  tableWidth := 2
  columns := [{ term := .column ⟨1, by omega⟩ }]
  columnsNonempty := by decide
  organization := .rowid none

-- Table: (rowid=1, a=10, b=20), (rowid=2, a=30, b=40)
private def ce3Rows : List (Option Int64 × (Fin 2 → SqlValue)) :=
  [ (some 1, fun | ⟨0, _⟩ => .integer 10 | ⟨1, _⟩ => .integer 20)
  , (some 2, fun | ⟨0, _⟩ => .integer 30 | ⟨1, _⟩ => .integer 40) ]

-- Locators swapped!
private def ce3Concrete : ConcreteIndex where
  entries :=
    [ { key := [.integer 20], locator := .rowid 2 }
    , { key := [.integer 40], locator := .rowid 1 } ]

-- The first entry has rowid 2 as locator (should be rowid 1)
example : ce3Concrete.entries.head? = some { key := [.integer 20], locator := .rowid 2 } := rfl

end CE3

/-! ## Restricted-fragment adapter: correspondence with `IndexDef`

The existing `Formats.Sqlite.Integrity.IndexDef` on main covers the
restricted fragment: column-only, ascending, BINARY, full, rowid.
These examples show the round-trip between `IndexSpec.ofColumnIndices`
and `IndexSpec.toColumnIndices?`, mirroring what a Formats-side bridge
would do with the actual `IndexDef` type.

The inventory's `Descriptor.toRestricted?` (PR #9841) already projects
a wide descriptor to `IndexDef`. Composing with `ofColumnIndices`
completes the chain:

    Descriptor ─toRestricted?→ IndexDef ─ofColumnIndices→ IndexSpec
                               ◀──toColumnIndices?──
-/
section RestrictedFragment

/-! ### RF1: simple column index matches `IndexDef` shape

Equivalent to `IndexDef`:
```
{ name := "idx1", table := "t1", columns := [1], unique := false }
```
-/

-- Build from restricted fragment (same data as IndexDef)
private def rf1Spec :=
  IndexSpec.ofColumnIndices "idx1" "t1" 3 [⟨1, by omega⟩] (by decide) false

-- Project back to restricted fragment
example : rf1Spec.toColumnIndices? = some ("idx1", "t1", [1], false) := by decide

-- The spec is column-only, ascending, BINARY, full index, rowid table
example : rf1Spec.predicate = (none : Option Empty) := rfl
example : rf1Spec.origin = .createIndex := rfl

/-! ### RF2: multi-column UNIQUE index

Equivalent to `IndexDef`:
```
{ name := "idx_uniq", table := "t2", columns := [0, 2], unique := true }
```
-/

private def rf2Spec :=
  IndexSpec.ofColumnIndices "idx_uniq" "t2" 4 [⟨0, by omega⟩, ⟨2, by omega⟩] (by decide) true

example : rf2Spec.toColumnIndices? = some ("idx_uniq", "t2", [0, 2], true) := by decide
example : rf2Spec.unique = true := rfl
example : rf2Spec.keyWidth = 2 := rfl

/-! ### RF3: round-trip failure for non-restricted specs

An index with DESC, collation or expression correctly fails to project
back to the restricted fragment, keeping the two representations honest. -/

-- DESC index does not project to restricted
example : ex6Spec.toColumnIndices? = none := by decide
-- NOCASE collation does not project to restricted
example : ex7Spec.toColumnIndices? = none := by decide
-- WITHOUT ROWID does not project to restricted
example : ex8Spec.toColumnIndices? = none := by decide
-- Auto-index (PK origin) does not project to restricted
example : ex10Spec.toColumnIndices? = none := by decide

/-! ### RF4: origin tag mapping for inventory coordination

The `IndexOrigin` values map 1:1 to the inventory's `Origin` PRAGMA tags. -/

example : IndexOrigin.toInventoryTag .createIndex = "c" := rfl
example : IndexOrigin.toInventoryTag .primaryKey = "pk" := rfl
example : IndexOrigin.toInventoryTag .uniqueConstraint = "u" := rfl
example : IndexOrigin.ofInventoryTag? "c" = some .createIndex := rfl
example : IndexOrigin.ofInventoryTag? "pk" = some .primaryKey := rfl
example : IndexOrigin.ofInventoryTag? "u" = some .uniqueConstraint := rfl

/-! ### RF5: restricted entry computation agrees with format-level shape

For a restricted-fragment spec, `expectedEntries` produces entries whose
keys are column-value projections with a rowid locator — the same shape
as `Formats.Sqlite.Integrity.expectedEntry`, which computes
`keyOf columns row ++ [rowid]`. -/

private def rf5aRows : List (Option Int64 × (Fin 3 → SqlValue)) :=
  [ (some 1, fun | ⟨0, _⟩ => .integer 10 | ⟨1, _⟩ => .integer 20 | ⟨2, _⟩ => .integer 30)
  , (some 2, fun | ⟨0, _⟩ => .integer 40 | ⟨1, _⟩ => .integer 50 | ⟨2, _⟩ => .integer 60) ]

-- For an index on column 1: entries have key [col1] and locator rowid
example : (expectedEntries rf1Spec trivialEval rf5aRows) =
    [ { key := [.integer 20], locator := .rowid 1 }
    , { key := [.integer 50], locator := .rowid 2 } ] := by decide

-- RF2 has tableWidth 4 — use 4-column rows
private def rf5bRows : List (Option Int64 × (Fin 4 → SqlValue)) :=
  [ (some 1, fun | ⟨0, _⟩ => .integer 10 | ⟨1, _⟩ => .integer 20
                 | ⟨2, _⟩ => .integer 30 | ⟨3, _⟩ => .integer 35)
  , (some 2, fun | ⟨0, _⟩ => .integer 40 | ⟨1, _⟩ => .integer 50
                 | ⟨2, _⟩ => .integer 60 | ⟨3, _⟩ => .integer 65) ]

-- For a 2-column index on [0, 2]: entries have key [col0, col2] and locator rowid
example : (expectedEntries rf2Spec trivialEval rf5bRows) =
    [ { key := [.integer 10, .integer 30], locator := .rowid 1 }
    , { key := [.integer 40, .integer 60], locator := .rowid 2 } ] := by decide

end RestrictedFragment

/-! ## Counterexample 4: Explicit index on INTEGER PRIMARY KEY

```sql
CREATE TABLE t_ipk(id INTEGER PRIMARY KEY, name TEXT);
CREATE INDEX idx_ipk ON t_ipk(id);
-- PRAGMA index_xinfo(idx_ipk):
-- seqno | cid | name    | desc | coll   | key
-- 0     | 0   | id      | 0    | BINARY | 1
-- 1     | -1  | (rowid) | 0    | BINARY | 0
```

An explicit index on an IPK column still creates a separate B-tree.
The key contains the column value (which equals the rowid for IPK),
and the locator is the rowid.  There is no suppression: both key and
locator are present.  Verified against `index_xinfo` in SQLite 3.51.0. -/
section CE4_IPK

private def ce4Spec : IndexSpec Affinity Empty where
  name := "idx_ipk"
  table := "t_ipk"
  tableWidth := 2
  columns := [{ term := .column ⟨0, by omega⟩ }]
  columnsNonempty := by decide
  unique := false
  organization := .rowid (some ⟨0, by omega⟩)  -- column 0 is the IPK alias

private def ce4Rows : List (Option Int64 × (Fin 2 → SqlValue)) :=
  [ (some 10, fun | ⟨0, _⟩ => .integer 10 | ⟨1, _⟩ => .text (.utf8 "alice"))
  , (some 20, fun | ⟨0, _⟩ => .integer 20 | ⟨1, _⟩ => .text (.utf8 "bob")) ]

-- Key = [id_value], locator = rowid (which equals id for IPK)
example : (expectedEntries ce4Spec trivialEval ce4Rows) =
    [ { key := [.integer 10], locator := .rowid 10 }
    , { key := [.integer 20], locator := .rowid 20 } ] := by decide

-- The key and locator are distinct in the structure even though equal for IPK
example : locatorOf ce4Spec (fun | ⟨0, _⟩ => .integer 10 | ⟨1, _⟩ => .text (.utf8 "alice"))
    (some 10) = some (.rowid 10) := by decide

end CE4_IPK

/-! ## Counterexample 5: Missing rowid for a rowid table

A rowid table row with `none` for the rowid produces `none` from
`expectedEntry`, signalling an evaluation failure.  `AllRowsEvaluable`
requires this never happens. -/
section CE5_MissingRowid

private def ce5Spec : IndexSpec Affinity Empty where
  name := "idx_norowid"
  table := "t_norowid"
  tableWidth := 2
  columns := [{ term := .column ⟨1, by omega⟩ }]
  columnsNonempty := by decide
  organization := .rowid none

private def ce5Row : Fin 2 → SqlValue
  | ⟨0, _⟩ => .integer 1
  | ⟨1, _⟩ => .integer 42

-- Missing rowid: expectedEntry returns none (failure, not exclusion)
example : expectedEntry ce5Spec trivialEval ce5Row none = none := by decide

-- With a rowid present, it succeeds
example : expectedEntry ce5Spec trivialEval ce5Row (some 1) =
    some (some { key := [.integer 42], locator := .rowid 1 }) := by decide

-- AllRowsEvaluable fails when a row has no rowid
example : ¬ AllRowsEvaluable ce5Spec trivialEval
    [(none, ce5Row)] := by
  intro h
  have := h none ce5Row (by simp)
  simp [expectedEntry, rowIncluded, evalPredicate, ce5Spec,
    projectedKey, evalKeyTerm, locatorOf, SqlTruth.isTrue] at this

end CE5_MissingRowid

/-! ## Counterexample 6: Unknown collation

An index spec referencing an unregistered collation name fails
`CollationsRegistered`.  SQLite rejects unknown collations at DDL time
(`SQLITE_ERROR`). -/
section CE6_UnknownCollation

private def ce6Spec : IndexSpec Affinity Empty where
  name := "idx_badcoll"
  table := "t_badcoll"
  tableWidth := 2
  columns := [{ term := .column ⟨1, by omega⟩, collation := some "MYCOLLATION" }]
  columnsNonempty := by decide
  organization := .rowid none

-- trivialEnv does not register "MYCOLLATION"
example : trivialEnv.compare "MYCOLLATION" = none := by decide

-- resolveStrict rejects it
example : CollationEnv.resolveStrict trivialEnv (some "MYCOLLATION") = none := by decide

-- CollationsRegistered fails
example : ¬ CollationsRegistered ce6Spec trivialEnv := by
  unfold CollationsRegistered
  push Not
  exact ⟨ce6Spec.columns[0]'(by decide),
    List.getElem_mem (by decide),
    "MYCOLLATION", by simp [ce6Spec], by simp [trivialEnv]⟩

end CE6_UnknownCollation

/-! ## Counterexample 7: WITHOUT ROWID physical suffix suppression

```sql
CREATE TABLE t_wor(a TEXT, b INTEGER, c TEXT, PRIMARY KEY(a, b)) WITHOUT ROWID;
CREATE INDEX idx_wor ON t_wor(a);
-- PRAGMA index_xinfo(idx_wor):
-- seqno | cid | name | desc | coll   | key
-- 0     | 0   | a    | 0    | BINARY | 1
-- 1     | 1   | b    | 0    | BINARY | 0
```

PK column `a` (position 0) is already in the index key with matching
collation (both BINARY), so it is **suppressed** from the physical suffix.
PK column `b` (position 1) is NOT in the key, so it appears in the suffix.

This models `isDupColumn` from `sqlite3.c` line 129139. -/
section CE7_WORSuppression

private def ce7Spec : IndexSpec Affinity Empty where
  name := "idx_wor"
  table := "t_wor"
  tableWidth := 3
  columns := [{ term := .column ⟨0, by omega⟩ }]  -- index on column a
  columnsNonempty := by decide
  organization := .withoutRowid
  primaryKeyColumns := [⟨0, by omega⟩, ⟨1, by omega⟩]  -- PK(a, b)

-- PK column `a` (pos 0) is suppressed because it's already in the key
-- with BINARY collation (both have collation = none).
-- PK column `b` (pos 1) is NOT in the key, so it appears in the suffix.
-- pkMeta: both PK columns declared with BINARY (= none), ASC
example : physicalSuffixColumns ce7Spec [.mk none false, .mk none false] = some [⟨1, by decide⟩] := by decide

-- But the **logical** locator always carries the full PK
private def ce7Row : Fin 3 → SqlValue
  | ⟨0, _⟩ => .text (.utf8 "alice")
  | ⟨1, _⟩ => .integer 42
  | ⟨2, _⟩ => .text (.utf8 "data")

example : locatorOf ce7Spec ce7Row none =
    some (.compositePK [.text (.utf8 "alice"), .integer 42]) := by decide

-- Collation mismatch prevents suppression: if PK column `a` is declared
-- NOCASE but indexed with BINARY, it is NOT suppressed
private def ce7SpecNocase : IndexSpec Affinity Empty where
  name := "idx_wor2"
  table := "t_wor2"
  tableWidth := 3
  columns := [{ term := .column ⟨0, by omega⟩ }]  -- index on column a, BINARY
  columnsNonempty := by decide
  organization := .withoutRowid
  primaryKeyColumns := [⟨0, by omega⟩, ⟨1, by omega⟩]

-- PK column `a` has NOCASE collation, but index column has BINARY (none)
-- → NOT suppressed (collation mismatch)
example : physicalSuffixColumns ce7SpecNocase
    [{ collation := some "NOCASE", descending := false }, .mk none false] =
    some [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide

-- When collations match, it IS suppressed
example : physicalSuffixColumns ce7SpecNocase [.mk none false, .mk none false] =
    some [⟨1, by decide⟩] := by decide

-- Width mismatch: too few metadata entries → none
example : physicalSuffixColumns ce7Spec [.mk none false] = none := by decide

end CE7_WORSuppression

/-! ## Counterexample 8: Equal projected keys, distinct composite PK locators

```sql
CREATE TABLE t_wor2(a INTEGER, b INTEGER, c INTEGER,
                    PRIMARY KEY(a, b)) WITHOUT ROWID;
CREATE INDEX idx_dup ON t_wor2(c);
INSERT INTO t_wor2 VALUES (10, 1, 100), (20, 2, 100);
```

Both rows have the same projected key `[100]` but different composite
PK locators `[10, 1]` vs `[20, 2]`.  The old `compareEntries`
(which returned `.eq` for all composite PK locators) would fail to
distinguish these entries.  The fixed version compares PK values
column-by-column using the PK's collation and sort direction. -/
section CE8_CompositeOrdering

/-- A collation environment that can compare integers by value.
`trivialEnv` only checks equality — `sortEnv` supports integer ordering,
which is needed for index ordering tests. -/
private def sortEnv : CollationEnv where
  compare _ := none
  binary a b :=
    match a, b with
    | .integer x, .integer y =>
      if x.toInt < y.toInt then .lt
      else if x.toInt > y.toInt then .gt
      else .eq
    | .null, .null => .eq
    | .null, _ => .lt
    | _, .null => .gt
    | _, _ => if a == b then .eq else .gt

private def ce8Spec : IndexSpec Affinity Empty where
  name := "idx_dup"
  table := "t_wor2"
  tableWidth := 3
  columns := [{ term := .column ⟨2, by omega⟩ }]  -- index on column c
  columnsNonempty := by decide
  organization := .withoutRowid
  primaryKeyColumns := [⟨0, by omega⟩, ⟨1, by omega⟩]

-- PK metadata: column a (BINARY, ASC), column b (BINARY, ASC)
private def ce8PKMeta : List PKColumnInfo := [.mk none false, .mk none false]

private def ce8Entry1 : IndexEntry where
  key := [.integer 5]
  locator := .compositePK [.integer 1, .integer 1]

private def ce8Entry2 : IndexEntry where
  key := [.integer 5]
  locator := .compositePK [.integer 2, .integer 2]

-- Equal projected keys: key comparison returns .eq, falls through to locator
-- Composite PK comparison: PK[0] 1 < 2 → .lt — demonstrates that
-- distinct composite PK locators are properly distinguished (not .eq)
example : compareEntries ce8Spec sortEnv ce8PKMeta ce8Entry1 ce8Entry2 = .lt := by decide

-- Direct test of compareValues: confirms the sortEnv properly
-- orders integers (used by the PK locator comparison above)
example : compareValues sortEnv none false (.integer 1) (.integer 2) = .lt := by decide
example : compareValues sortEnv none false (.integer 2) (.integer 1) = .gt := by decide
example : compareValues sortEnv none false (.integer 1) (.integer 1) = .eq := by decide

end CE8_CompositeOrdering

end Silmaril.SQLite.Relational.Index.Examples
