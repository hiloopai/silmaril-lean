module

import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.Defs
import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.Defs
import Batteries.Data.Except

open Silmaril.Formats (Bytes)
open Silmaril.Formats.Parquet
open Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection
open Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet (decode Readback)
open Silmaril.SQLite.Relational
open Silmaril.Formats.Sqlite.ResultInterop.Utf8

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

private def quotedText : String := "café\t\"quoted\"\r\n雪"

private def tsvFixture : List (TableRow ValueModel.sqlValue schema) :=
  [storedRow 41 10 (.integer (-2147483648)) none, storedRow (-5) 20 (.integer 0) (some ""),
   storedRow 29 30 (.integer 2147483647) (some "N"), storedRow 2 40 (.integer 9) (some quotedText),
   storedRow 77 50 (.integer 17) (some multibyte), storedRow 3 60 (.integer 17) (some multibyte),
   storedRow 26 70 (.integer (-1)) (some "T")]

private def tsvExpected : List (List SqlValue) :=
  [[.null, .integer (-2147483648)], [.text (.utf8 ""), .integer 0],
   [.text (.utf8 "N"), .integer 2147483647], [.text (.utf8 quotedText), .integer 9],
   [.text (.utf8 multibyte), .integer 17], [.text (.utf8 multibyte), .integer 17],
   [.text (.utf8 "T"), .integer (-1)]]

private def writeTsv (selection : Selection schema) (table : Snapshot) :
    IO Silmaril.Formats.Csv.Bytes :=
  match Csv.Projection.encode {} selection table with
  | .ok wire => pure wire
  | .error cause => throw (IO.userError s!"TSV write rejected: {repr cause}")

private def checkNul (selection : Selection schema) : IO Unit := do
  let table ← checked fixture
  check "TSV NUL is a wire refusal" (Csv.Projection.encode {} selection table =
    .error (.wire .unrepresentableWire))
  check "TSV preflight rejects NUL before applying the wire byte cap"
    (Csv.Projection.encodePreflight { maxBytes := 0 } selection table =
    .error (.wire .unrepresentableWire))

private def checkTsvHeader : IO Unit := do
  let headerSchema : TableSchema Affinity Empty := {
    schema with
      column i := if i.val = 3 then { schema.column i with name := "雪\t\"字\"\r\n" } else schema.column i
      uniqueNames := by decide
  }
  let .ok selection := resolve headerSchema "n" "雪\t\"字\"\r\n" true
    | throw (IO.userError "could not resolve the TSV header control")
  let some table := CheckedTable.check (sem := semantics) ([] : List (TableRow ValueModel.sqlValue headerSchema))
    | throw (IO.userError "expected an admitted empty SQLite table")
  let expected := "\"雪\t\"\"字\"\"\r\n\"\t\"n\"\r\n".toByteArray.data.toList
  let exact : Csv.Limits := ⟨expected.length, 0⟩
  check "empty TSV table measures the quoted multibyte header"
    (Csv.Projection.measure 0 selection table = .ok expected.length)
  check "header-only TSV at the exact cap"
    (Csv.Projection.encodePreflight exact selection table = .ok expected)
  check "one-under TSV header-only cap"
    (Csv.Projection.encodePreflight { exact with maxBytes := expected.length - 1 } selection table =
      .error (.byteLimit (expected.length - 1) expected.length))

private def nativeTsvChecks : IO Unit := do
  let table ← checked tsvFixture
  let selection ← select "n" "payload"
  let wire ← writeTsv selection table
  let exact : Csv.Limits := ⟨wire.length, tsvFixture.length⟩
  check "exact TSV caps" (Csv.Projection.encode exact selection table = .ok wire)
  check "exact preflight size and canonical bytes"
    (Csv.Projection.measure exact.maxRows selection table = .ok wire.length ∧
      Csv.Projection.encodePreflight exact selection table = .ok wire)
  check "TSV ordered readback at exact caps"
    ((Csv.decode exact selection.descriptor wire .tsv).map Csv.Readback.rows = .ok tsvExpected)
  check "TSV row cap before projection" (Csv.Projection.encode { exact with maxRows := 6 } selection table =
    .error (.rowLimit 6))
  check "TSV wire byte cap"
    (Csv.Projection.encode { exact with maxBytes := wire.length - 1 } selection table =
      .error (.byteLimit (wire.length - 1) wire.length))
  check "TSV preflight one-under refusal"
    (Csv.Projection.encodePreflight { exact with maxBytes := wire.length - 1 } selection table =
      .error (.byteLimit (wire.length - 1) wire.length))
  check "TSV preflight row cap before projection"
    (Csv.Projection.encodePreflight { exact with maxRows := 6 } selection table = .error (.rowLimit 6))
  let integerFirst ← select "n" "payload" false
  let reordered ← writeTsv integerFirst table
  check "reordered TSV preflight bytes"
    (Csv.Projection.encodePreflight exact integerFirst table = .ok reordered)
  check "TSV reordered schema"
    ((Csv.decode exact integerFirst.descriptor reordered .tsv).map Csv.Readback.rows =
      .ok (tsvExpected.map List.reverse))
  check "TSV header refusal"
    ((Csv.decode exact integerFirst.descriptor wire .tsv).map Csv.Readback.rows =
      .error (.wire .headerMismatch))
  checkNul selection
  let blob ← select "n" "outside"
  check "TSV storage-class refusal remains distinct" (Csv.Projection.encode {} blob table =
    .error (.result (.row 0 (.sqlite (.storageClass .text .blob)))))
  let over ← checked [storedRow 1 1 (.integer 2147483648) none]
  check "TSV range refusal remains distinct" (Csv.Projection.encode {} selection over =
    .error (.result (.row 0 (.sqlite (.integerOutOfRange 2147483648)))))
  check "preflight preserves projection validation errors"
    (Csv.Projection.encodePreflight { maxBytes := 0 } blob table =
      .error (.result (.row 0 (.sqlite (.storageClass .text .blob)))) ∧
      Csv.Projection.encodePreflight { maxBytes := 0 } selection over =
        .error (.result (.row 0 (.sqlite (.integerOutOfRange 2147483648)))))
  checkTsvHeader
  IO.println "SQLite checked projection TSV: exact preflight, order, null tags, quoting and NUL refusal passed"

private def checkTsvOracle (input nulInput output : System.FilePath) : IO Unit := do
  let selection ← select "n" "payload"
  let reference := (← IO.FS.readBinFile input).data.toList
  let referenceNul := (← IO.FS.readBinFile nulInput).data.toList
  check "CPython TSV decodes in the same order"
    ((Csv.decode {} selection.descriptor reference .tsv).map Csv.Readback.rows = .ok tsvExpected)
  check "CPython NUL-containing TSV import refuses"
    ((Csv.decode {} selection.descriptor referenceNul .tsv).map Csv.Readback.rows =
      .error (.wire .malformedWire))
  checkNul selection
  let table ← checked tsvFixture
  let limits : Csv.Limits := ⟨reference.length, tsvFixture.length⟩
  check "exact size from independent TSV" (Csv.Projection.measure limits.maxRows selection table =
    .ok reference.length)
  check "one byte below independent TSV size"
    (Csv.Projection.encodePreflight { limits with maxBytes := reference.length - 1 } selection table =
      .error (.byteLimit (reference.length - 1) reference.length))
  let .ok wire := Csv.Projection.encodePreflight limits selection table
    | throw (IO.userError "preflight refused the independently measured TSV size")
  IO.FS.writeBinFile output ⟨wire.toArray⟩

private def csvQuotedText : String := "café,\"quoted\"\r\n雪"

private def csvFixture : List (TableRow ValueModel.sqlValue schema) :=
  tsvFixture.set 3 (storedRow 2 40 (.integer 9) (some csvQuotedText))

private def csvExpected : List (List SqlValue) :=
  tsvExpected.set 3 [.text (.utf8 csvQuotedText), .integer 9]

private def checkCsvHeader : IO Unit := do
  let headerSchema : TableSchema Affinity Empty := {
    schema with
      column i := if i.val = 3 then { schema.column i with name := "雪,\"字\"\r\n" } else schema.column i
      uniqueNames := by decide
  }
  let .ok selection := resolve headerSchema "n" "雪,\"字\"\r\n" true
    | throw (IO.userError "could not resolve the CSV header control")
  let some table := CheckedTable.check (sem := semantics) ([] : List (TableRow ValueModel.sqlValue headerSchema))
    | throw (IO.userError "expected an admitted empty SQLite table")
  let expected := "\"雪,\"\"字\"\"\r\n\",\"n\"\r\n".toByteArray.data.toList
  let exact : Csv.Limits := ⟨expected.length, 0⟩
  check "empty CSV emits and measures the quoted multibyte header"
    (Csv.Projection.measureWith .csv 0 selection table = .ok expected.length ∧
      Csv.Projection.encodePreflightWith .csv exact selection table = .ok expected)
  check "one-under CSV header-only cap"
    (Csv.Projection.encodePreflightWith .csv { exact with maxBytes := expected.length - 1 } selection table =
      .error (.byteLimit (expected.length - 1) expected.length))

private def checkCsvErrors (selection : Selection schema) : IO Unit := do
  let nul ← checked fixture
  let tab ← checked tsvFixture
  let tiny : Csv.Limits := { maxBytes := 0 }
  for table in [nul, tab] do
    check "CSV reports its lexical refusal before the byte cap"
      (Csv.Projection.encodeWith .csv tiny selection table = .error (.wire .unrepresentableWire) ∧
        Csv.Projection.encodePreflightWith .csv tiny selection table = .error (.wire .unrepresentableWire))
  let late ← checked (fixture ++ [storedRow 26 70 (.integer 2147483648) none])
  check "stock CSV narrowing error in a later row precedes lexical refusal"
    (Csv.Projection.encodeWith .csv tiny selection late =
      .error (.result (.row 6 (.sqlite (.integerOutOfRange 2147483648)))) ∧
      Csv.Projection.encodePreflightWith .csv tiny selection late =
        .error (.result (.row 6 (.sqlite (.integerOutOfRange 2147483648)))))
  check "CSV row cap precedes conversion and lexical failures"
    (Csv.Projection.encodePreflightWith .csv { tiny with maxRows := 6 } selection late =
      .error (.rowLimit 6))
  let lexical : Row selection.descriptor := fun i =>
    if i.val = 0 then some (.primitive (.utf8 nulText)) else some (.primitive (.int32 9))
  let wrong : Row selection.descriptor := fun _ => some (.primitive (.int32 9))
  check "typed print error takes precedence over earlier unrepresentable wire"
    (Csv.Projection.Internal.measureTableWith .csv selection.descriptor [lexical, wrong] =
      .error (.printCell 0) ∧
      Silmaril.Formats.Csv.Typed.Utf8.encode (Csv.csvSchema selection.descriptor) Csv.codecs
        [lexical, wrong] .csv = .error (.printCell 0))

private def nativeCsvChecks : IO Unit := do
  let table ← checked csvFixture
  let selection ← select "n" "payload"
  let .ok wire := Csv.Projection.encodeWith .csv {} selection table
    | throw (IO.userError "stock CSV refused the ordered rows")
  let exact : Csv.Limits := ⟨wire.length, csvFixture.length⟩
  check "exact CSV preflight and stock bytes"
    (Csv.Projection.measureWith .csv exact.maxRows selection table = .ok wire.length ∧
      Csv.Projection.encodePreflightWith .csv exact selection table = .ok wire)
  check "one-under CSV byte cap"
    (Csv.Projection.encodePreflightWith .csv { exact with maxBytes := wire.length - 1 } selection table =
      .error (.byteLimit (wire.length - 1) wire.length))
  check "CSV readback preserves nulls, values and row order"
    ((Csv.decode exact selection.descriptor wire .csv).map Csv.Readback.rows = .ok csvExpected)
  let integerFirst ← select "n" "payload" false
  let .ok reordered := Csv.Projection.encodePreflightWith .csv exact integerFirst table
    | throw (IO.userError "CSV refused reversed columns")
  check "reordered CSV header and selected cells"
    ((Csv.decode exact integerFirst.descriptor reordered .csv).map Csv.Readback.rows =
      .ok (csvExpected.map List.reverse))
  checkCsvHeader
  checkCsvErrors selection
  IO.println "SQLite checked projection CSV: exact preflight, order, quoting and stock refusals passed"

private def checkCsvOracle (input nulInput output : System.FilePath) : IO Unit := do
  let selection ← select "n" "payload"
  let reference := (← IO.FS.readBinFile input).data.toList
  let referenceNul := (← IO.FS.readBinFile nulInput).data.toList
  check "CPython CSV decodes in SQLite order"
    ((Csv.decode {} selection.descriptor reference .csv).map Csv.Readback.rows = .ok csvExpected)
  check "CPython NUL-containing CSV import refuses"
    ((Csv.decode {} selection.descriptor referenceNul .csv).map Csv.Readback.rows =
      .error (.wire .malformedWire))
  checkCsvErrors selection
  let table ← checked csvFixture
  let limits : Csv.Limits := ⟨reference.length, csvFixture.length⟩
  check "preflight counts the exact independent CSV extent"
    (Csv.Projection.measureWith .csv limits.maxRows selection table = .ok reference.length)
  check "one byte below independent CSV size"
    (Csv.Projection.encodePreflightWith .csv { limits with maxBytes := reference.length - 1 } selection table =
      .error (.byteLimit (reference.length - 1) reference.length))
  let .ok wire := Csv.Projection.encodePreflightWith .csv limits selection table
    | throw (IO.userError "preflight refused the independently measured CSV size")
  IO.FS.writeBinFile output ⟨wire.toArray⟩

public def main : List String → IO Unit
  | [] => nativeChecks *> nativeTsvChecks *> nativeCsvChecks
  | [path] => exportFixture path
  | ["tsv", input, nulInput, output] => checkTsvOracle input nulInput output
  | ["csv", input, nulInput, output] => checkCsvOracle input nulInput output
  | _ => throw (IO.userError "expected no arguments, one Parquet path, or csv|tsv INPUT NUL_INPUT OUTPUT")
