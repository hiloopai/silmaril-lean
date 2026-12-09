module

import Silmaril.Semantics.SQLite.Relational.SelectWhere.Thms

/-!
# Executable SELECT-WHERE examples and pinned SQLite oracle data

The examples are kernel-computed Lean evaluations, not calls to the native
`sqlite3` CLI.  The `pinnedOracle3541*` values record selected SQLite 3.54.1
comparison points for later catalog/parser/profile integration; they do not make
a global runtime-fidelity claim for the checked reference profile.
-/

namespace Silmaril.SQLite.Relational.SelectWhere.Examples

open Silmaril.SQLite.Relational (SqlValue Text)
open Silmaril.SQLite.Relational.SelectWhere

private abbrev int (n : Int) : SqlValue := .integer (Int64.ofInt n)
private abbrev txt (s : String) : SqlValue := .text (Text.utf8 s)
private abbrev blob (s : String) : SqlValue := .blob s.toUTF8
private abbrev nul : SqlValue := .null
private abbrev realBits (bits : UInt64) : SqlValue := SqlValue.ofRealBits bits
private abbrev realOne : SqlValue := realBits realOneBits
private abbrev realOnePointFive : SqlValue := realBits 0x3ff8000000000000
private abbrev txtUtf16LEBytes (s : String) : SqlValue := .text ⟨.utf16le, s.toUTF8⟩
private abbrev invalidUtf8Text : SqlValue := .text ⟨.utf8, ⟨#[0xff]⟩⟩

private abbrev c0_3 : Fin 3 := ⟨0, by decide⟩
private abbrev c1_3 : Fin 3 := ⟨1, by decide⟩
private abbrev c2_3 : Fin 3 := ⟨2, by decide⟩

/--
A single-table profile query:

```sql
SELECT typeof(a) AS ty, ifnull(b, 7) AS b0, length(c) AS clen
FROM t
WHERE a = 2;
```
-/
private def singleQuery : Select1 3 where
  labels := ["ty", "b0", "clen"]
  projection := [
    .typeof1 (.col c0_3),
    .ifnull2 (.col c1_3) (.lit (int 7)),
    .length1 (.col c2_3)
  ]
  predicate := .eq (.col c0_3) (.lit (int 2))

private def singleRows : List (List SqlValue) := [
  [int 1, nul, txt "abc"],
  [int 2, nul, txt "xyz"],
  [int 2, int 99, txt "qq"]
]

private def singleExpectedRows : List (List SqlValue) := [
  [txt "integer", int 7, int 3],
  [txt "integer", int 99, int 2]
]

example : evalSelect1 checkedReferenceProfile singleQuery singleRows =
    .ok (Answer.ofRows ["ty", "b0", "clen"] singleExpectedRows) := rfl

example : evalSelectN checkedReferenceProfile (lift1N singleQuery) (singleRows.map fun row => [row]) =
    evalSelect1 checkedReferenceProfile singleQuery singleRows :=
  eval_lift1N checkedReferenceProfile singleQuery singleRows

/-- A completed success is observable as an answer. -/
example : Full.success (Result.toFull (evalSelect1 checkedReferenceProfile singleQuery singleRows)) =
    some (Answer.ofRows ["ty", "b0", "clen"] singleExpectedRows) := rfl

/-- A prefix is not a completed success. -/
example : Full.success (.prefix ["ty"] [[txt "integer"]]) = none := rfl

/-- A zero-row success is distinct from a one-row success containing SQL NULL. -/
example : Answer.ofRows ["x"] [] ≠ Answer.ofRows ["x"] [[nul]] :=
  zeroRows_ne_oneNullRow ["x"]

/-- Raw NaN REAL input is outside this reference profile as a REAL: SQLite-style
input normalization maps it to SQL NULL before it can reach `SqlValue.real`. -/
example : SqlValue.ofRealBits 0x7ff8000000000000 = nul := by decide

/-- Pinned scalar edge case: `SELECT 1 = 1.0, 1 = '1', typeof(1.0)`. -/
private def scalarEdgeQuery : Select1 0 where
  labels := ["int_real", "int_text", "ty"]
  projection := [
    .eq (.lit (int 1)) (.lit realOne),
    .eq (.lit (int 1)) (.lit (txt "1")),
    .typeof1 (.lit realOne)
  ]
  predicate := .lit (int 1)

example : evalSelect1 checkedReferenceProfile scalarEdgeQuery [[]] =
    .ok (Answer.ofRows ["int_real", "int_text", "ty"] [[int 1, int 0, txt "real"]]) := rfl

/-- Pinned predicate edge case: `SELECT 'text-one' WHERE '1'` keeps its row. -/
private def textPredicateQuery : Select1 0 where
  labels := ["v"]
  projection := [.lit (txt "text-one")]
  predicate := .lit (txt "1")

example : evalSelect1 checkedReferenceProfile textPredicateQuery [[]] =
    .ok (Answer.ofRows ["v"] [[txt "text-one"]]) := rfl

/-- Pinned predicate edge case: `SELECT 'real-nonzero' WHERE 1.5` keeps its row. -/
private def realPredicateQuery : Select1 0 where
  labels := ["v"]
  projection := [.lit (txt "real-nonzero")]
  predicate := .lit realOnePointFive

example : evalSelect1 checkedReferenceProfile realPredicateQuery [[]] =
    .ok (Answer.ofRows ["v"] [[txt "real-nonzero"]]) := rfl

/-- Pinned `length/1` edge cases: UTF-8 character count, BLOB byte count and
NUL-terminated text length. -/
private def lengthEdgeQuery : Select1 0 where
  labels := ["text_len", "blob_len", "nul_len"]
  projection := [
    .length1 (.lit (txt "é")),
    .length1 (.lit (blob "é")),
    .length1 (.lit (txt "a\x00b"))
  ]
  predicate := .lit (int 1)

example : evalSelect1 checkedReferenceProfile lengthEdgeQuery [[]] =
    .ok (Answer.ofRows ["text_len", "blob_len", "nul_len"] [[int 1, int 2, int 1]]) := rfl

/-- Unsupported profile-sensitive text truthiness is rejected rather than
exposed as a false SQLite answer. -/
private def unsupportedTextTruthQuery : Select1 0 where
  labels := ["x"]
  projection := [.lit (int 1)]
  predicate := .lit (txt "abc")

example : evalSelect1 checkedReferenceProfile unsupportedTextTruthQuery [[]] =
    .error (.truthUnsupported (txt "abc")) := rfl

example : Full.success (Result.toFull (evalSelect1 checkedReferenceProfile unsupportedTextTruthQuery [[]])) =
    none := rfl

/-- Text/text equality is admitted only for canonical UTF-8 bytewise comparison;
encoding-mismatched text is not exposed as an unequal SQLite answer. -/
private def unsupportedTextEncodingEqualQuery : Select1 0 where
  labels := ["x"]
  projection := [.eq (.lit (txt "a")) (.lit (txtUtf16LEBytes "a"))]
  predicate := .lit (int 1)

example : evalSelect1 checkedReferenceProfile unsupportedTextEncodingEqualQuery [[]] =
    .error (.equalUnsupported (txt "a") (txtUtf16LEBytes "a")) := rfl

/-- Invalid UTF-8 text comparison is likewise outside the reference input domain. -/
private def unsupportedInvalidUtf8EqualQuery : Select1 0 where
  labels := ["x"]
  projection := [.eq (.lit invalidUtf8Text) (.lit invalidUtf8Text)]
  predicate := .lit (int 1)

example : evalSelect1 checkedReferenceProfile unsupportedInvalidUtf8EqualQuery [[]] =
    .error (.equalUnsupported invalidUtf8Text invalidUtf8Text) := rfl

private abbrev l0 : Fin 1 := ⟨0, by decide⟩
private abbrev r0 : Fin 2 := ⟨0, by decide⟩
private abbrev r1 : Fin 2 := ⟨1, by decide⟩

/--
A two-table query with duplicate-preserving bag semantics:

```sql
SELECT l.id AS id, r.name AS name
FROM l, r
WHERE l.id = r.id;
```
-/
private def twoTableQuery : Select2 1 2 where
  labels := ["id", "name"]
  projection := [.col (.inl l0), .col (.inr r1)]
  predicate := .eq (.col (.inl l0)) (.col (.inr r0))

private def leftRows : List (List SqlValue) := [[int 1], [int 2], [int 2]]
private def rightRows : List (List SqlValue) := [[int 2, txt "two"], [int 3, txt "three"], [int 2, txt "deux"]]

private def twoTableExpectedRows : List (List SqlValue) := [
  [int 2, txt "two"],
  [int 2, txt "deux"],
  [int 2, txt "two"],
  [int 2, txt "deux"]
]

example : evalSelect2 checkedReferenceProfile twoTableQuery leftRows rightRows =
    .ok (Answer.ofRows ["id", "name"] twoTableExpectedRows) := rfl

example : evalSelectN checkedReferenceProfile (lift2N twoTableQuery) (productRows2 leftRows rightRows) =
    evalSelect2 checkedReferenceProfile twoTableQuery leftRows rightRows :=
  eval_lift2N checkedReferenceProfile twoTableQuery leftRows rightRows

/-- A pinned, standard-informed oracle record for future parser/catalog wiring.
`observedRows` records one CLI sequence; `answer` is the semantic observation.
For unordered SELECTs, use `answer.rows`, not `observedRows`, in the theorem. -/
structure PinnedOracle where
  sqliteVersion : String
  sql : String
  observedRows : List (List SqlValue)
  answer : Answer

/-- SQLite 3.54.1 oracle for `singleQuery`, with `.mode quote`-style row data
transcribed into semantic values. -/
def pinnedOracle3541Single : PinnedOracle where
  sqliteVersion := "3.54.1"
  sql := "CREATE TABLE t(a,b,c); INSERT INTO t VALUES (1,NULL,'abc'),(2,NULL,'xyz'),(2,99,'qq'); SELECT typeof(a), ifnull(b,7), length(c) FROM t WHERE a=2;"
  observedRows := singleExpectedRows
  answer := Answer.ofRows ["ty", "b0", "clen"] singleExpectedRows

/-- SQLite 3.54.1 oracle for scalar comparison and `typeof(1.0)` edges. -/
def pinnedOracle3541ScalarEdges : PinnedOracle where
  sqliteVersion := "3.54.1"
  sql := "SELECT 1 = 1.0 AS int_real, 1 = '1' AS int_text, typeof(1.0) AS ty;"
  observedRows := [[int 1, int 0, txt "real"]]
  answer := Answer.ofRows ["int_real", "int_text", "ty"] [[int 1, int 0, txt "real"]]

/-- SQLite 3.54.1 oracle for the admitted text-truthiness edge. -/
def pinnedOracle3541TextTruthEdge : PinnedOracle where
  sqliteVersion := "3.54.1"
  sql := "SELECT 'text-one' AS v WHERE '1';"
  observedRows := [[txt "text-one"]]
  answer := Answer.ofRows ["v"] [[txt "text-one"]]

/-- SQLite 3.54.1 oracle for the admitted REAL-truthiness edge. -/
def pinnedOracle3541RealTruthEdge : PinnedOracle where
  sqliteVersion := "3.54.1"
  sql := "SELECT 'real-nonzero' AS v WHERE 1.5;"
  observedRows := [[txt "real-nonzero"]]
  answer := Answer.ofRows ["v"] [[txt "real-nonzero"]]

/-- SQLite 3.54.1 oracle for `length/1` text, BLOB and embedded-NUL edges. -/
def pinnedOracle3541LengthEdges : PinnedOracle where
  sqliteVersion := "3.54.1"
  sql := "SELECT length('é') AS text_len, length(CAST('é' AS BLOB)) AS blob_len, length('a'||char(0)||'b') AS nul_len;"
  observedRows := [[int 1, int 2, int 1]]
  answer := Answer.ofRows ["text_len", "blob_len", "nul_len"] [[int 1, int 2, int 1]]

/-- SQLite 3.54.1 oracle for the two-table duplicate example. No ORDER BY is
claimed; `observedRows` is the sequence produced by the hash-checked 3.54.1 CLI
in this fixture, while `answer` is the duplicate-preserving bag. -/
def pinnedOracle3541TwoTable : PinnedOracle where
  sqliteVersion := "3.54.1"
  sql := "CREATE TABLE l(id); CREATE TABLE r(id,name); INSERT INTO l VALUES (1),(2),(2); INSERT INTO r VALUES (2,'two'),(3,'three'),(2,'deux'); SELECT l.id, r.name FROM l, r WHERE l.id=r.id;"
  observedRows := [[int 2, txt "deux"], [int 2, txt "two"], [int 2, txt "deux"], [int 2, txt "two"]]
  answer := Answer.ofRows ["id", "name"] twoTableExpectedRows

end Silmaril.SQLite.Relational.SelectWhere.Examples
