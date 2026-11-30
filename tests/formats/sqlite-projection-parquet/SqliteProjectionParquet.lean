module

import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.Defs
import Batteries.Data.Except

open Silmaril.Formats (Bytes)
open Silmaril.Formats.Parquet
open Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection
open Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet (decode Readback)
open Silmaril.SQLite.Relational

private def schema : TableSchema Affinity Empty where
  mode := .dynamic
  width := 5
  column i :=
    { name := #["pk", "seq", "n", "payload", "outside"][i]
      type := .dynamic (some (if i = 0 then "INT" else if i = 3 then "TEXT" else if i = 4 then "BLOB" else "INTEGER"))
        (if i = 3 then .text else if i = 4 then .blob else .integer)
      notNull := i == 1 || i == 2 }
  uniqueNames := by decide
  organization := .rowid none
  generation _ := none
  suppliedExists := ⟨0, rfl⟩
  inputsSupplied := by simp
  primaryKey := some ⟨0, []⟩
  primaryKeySupplied := by intros; rfl
  organizationKey := True.intro

private def semantics : TableSemantics SqlValue Affinity Empty where
  evalGenerated e := e.elim
  evalCheck e := e.elim
  keyEqual _ _ left right := decide (left = right)
  foreignEqual _ _ left right := decide (left = right)

private abbrev Snapshot := CheckedTable ValueModel.sqlValue semantics schema

private def storedRow (pk seq : Int64) (n : SqlValue) (payload : Option String) :
    TableRow ValueModel.sqlValue schema :=
  let values := [.integer pk, .integer seq, n, (payload.map (SqlValue.text ∘ Text.utf8)).getD .null,
    SqlValue.blob ⟨#[0xc3, 0xa9]⟩]
  TableRow.ofCells pk (fun i => ⟨values[i.val]'(by change i.val < 5; exact i.isLt), rfl⟩)

private def nulText : String := "雪" ++ String.singleton (Char.ofNat 0) ++ "🙂"
private def multibyte : String := "雪🙂e" ++ String.singleton (Char.ofNat 0x301)

/-- The input list represents the supplied `seq` order, with rowids deliberately
out of order. Two rows project to the same pair of storage values. -/
private def fixture : List (TableRow ValueModel.sqlValue schema) :=
  [storedRow 41 10 (.integer (-2147483648)) none, storedRow (-5) 20 (.integer 0) (some ""),
   storedRow 29 30 (.integer 2147483647) (some nulText), storedRow 2 40 (.integer 9) (some "café,'\n雪"),
   storedRow 77 50 (.integer 17) (some multibyte), storedRow 3 60 (.integer 17) (some multibyte)]

private def expected : List (List SqlValue) :=
  [[.null, .integer (-2147483648)], [.text (.utf8 ""), .integer 0],
   [.text (.utf8 nulText), .integer 2147483647], [.text (.utf8 "café,'\n雪"), .integer 9],
   [.text (.utf8 multibyte), .integer 17], [.text (.utf8 multibyte), .integer 17]]

private def expectedDescriptor : Silmaril.Formats.Sqlite.ResultInterop.Utf8.Descriptor :=
  ⟨true, ("n", false), ("payload", true)⟩

private def check (description : String) (holds : Prop) [Decidable holds] : IO Unit :=
  unless holds do throw (IO.userError s!"SQLite table projection: {description}")

private def checked (rows : List (TableRow ValueModel.sqlValue schema)) : IO Snapshot := do
  let .some table := CheckedTable.check (sem := semantics) rows
    | throw (IO.userError "expected admitted SQLite table")
  return table

private def select (integer text : String) (textFirst : Bool := true) : IO (Selection schema) := do
  let .ok selection := resolve schema integer text textFirst
    | throw (IO.userError s!"could not resolve {integer} and {text}")
  return selection

private def write (selection : Selection schema) (table : Snapshot) : IO Bytes :=
  match encode {} selection table with
  | .ok wire => return wire
  | .error cause => throw (IO.userError s!"Parquet write rejected: {repr cause}")

private def nativeChecks : IO Unit := do
  let table ← checked fixture
  let selection ← select "n" "payload"
  check "ordered fields and nullability" (selection.descriptor = expectedDescriptor)
  check "source observation" (observe selection table = expected)
  let wire ← write selection table
  check "binary readback" ((decode {} expectedDescriptor wire).map Readback.rows = .ok expected)
  let intFirst ← select "n" "payload" false
  check "reordered columns" (observe intFirst table = expected.map List.reverse)
  let intWire ← write intFirst table
  check "reordered binary readback" ((decode {} intFirst.descriptor intWire).map Readback.rows =
    .ok (expected.map List.reverse))
  let reversed ← checked fixture.reverse
  check "reordered input snapshot" (observe selection reversed = expected.reverse)
  let without := { schema with organization := .withoutRowid, organizationKey := rfl }
  check "WITHOUT ROWID primary key" (required without ⟨0, by decide⟩ = true)
  check "ordinary ROWID primary key remains nullable" (required schema ⟨0, by decide⟩ = false)
  check "table NOT NULL admission"
    ((CheckedTable.check (sem := semantics) [storedRow 4 1 .null none]).isNone = true)
  check "missing source column" ((resolve schema "n" "missing" true).map (·.descriptor) =
    .error (.missingColumn "missing"))
  check "same source column" ((resolve schema "n" "n" false).map (·.descriptor) = .error (.sameColumn "n"))
  let blob ← select "n" "outside"
  check "BLOB remains BLOB even when its bytes form UTF-8" (encode {} blob table =
    .error (.result (.row 0 (.sqlite (.storageClass .text .blob)))))
  let over ← checked [storedRow 1 1 (.integer 2147483648) none]
  check "signed narrowing refusal" (encode {} selection over =
    .error (.result (.row 0 (.sqlite (.integerOutOfRange 2147483648)))))
  check "projection row cap" (encode { primitive.maxFileRows := 5 } selection table = .error (.rowLimit 5 6))
  IO.println "SQLite table projection native regressions passed"

private def exportFixture (path : System.FilePath) : IO Unit := do
  let table ← checked fixture
  let selection ← select "n" "payload"
  let wire ← write selection table
  IO.FS.writeBinFile path wire.data

public def main : List String → IO Unit
  | [] => nativeChecks
  | [path] => exportFixture path
  | _ => throw (IO.userError "expected no arguments or one Parquet output path")
