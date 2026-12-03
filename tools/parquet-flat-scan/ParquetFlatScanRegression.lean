module

import Silmaril.Formats.Parquet.FlatScan.Scalar.Defs
import Silmaril.Formats.Parquet.FlatColumn.Window.Selective.Tests
import Silmaril.Formats.Compression.Lz4Raw.History.Tests
import Silmaril.Formats.Compression.Lz4Frame.Linked.Tests
import Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress.Tests
import Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Tests
import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Tests
import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups.Tests
import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves.Tests
import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves.Thms
import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.Defs
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query.Prepared.Regression
import Silmaril.Data.IncludeBytes
import Batteries.Data.Except

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.FlatScan

private def assertThat (name : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError name)

private def success {α ε : Type} [Repr ε] (label : String) (answer : Except ε α) : IO α :=
  match answer with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{label}: {repr error}")

private def expectError {α : Type} (name : String) (result : Except (Error String) α)
    (expected : Error String) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"{name}: unexpected success")
  | .error error => assertThat s!"{name}: got {repr error}, expected {repr expected}" (error == expected)

private def v1 : Bytes := ⟨include_bytes "fixtures/flat-plain-v1.parquet"⟩
private def v2 : Bytes := ⟨include_bytes "fixtures/flat-plain-v2.parquet"⟩

private def requiredValue (row : Nat) : Option Int32 := some (Int32.ofInt (10 * (row : Int) - 17))
private def optionalValue (row : Nat) : Option Int32 :=
  if row % 3 = 0 then none else some (Int32.ofInt (-3 * (row : Int)))

/-- Compare the actual callback bytes to the independent PyArrow/Thrift window
for each page. Return that page's oracle slots without a second wire decoder. -/
private def oracle (source : Bytes) (windows : List (List (List (Nat × Nat)))) : DecodePage String :=
  let pages := windows.zipIdx.flatMap fun (columns, group) => columns.zipIdx.flatMap fun (pages, column) =>
    pages.zipIdx.map fun ((start, stop), page) =>
      let name := if column = 0 then "required_i32" else "optional_i32"
      let value := if column = 0 then requiredValue else optionalValue
      let slots := (List.range 4).map fun n => value (group * 12 + page * 4 + n)
      (name, Footer.fileBytes source start stop, slots)
  fun field _ body =>
    match pages.find? (fun (name, bytes, _) => field.name == name && body == bytes) with
    | some (_, _, slots) => .ok slots
    | none => .error "page bytes differ from the pinned oracle window"

private def v1Windows : List (List (List (Nat × Nat))) := [
  [[(23,39), (58,74), (93,109)], [(128,142), (161,179), (198,216)]],
  [[(235,251), (270,286), (305,321)], [(340,354), (373,391), (410,428)]]]
private def v2Windows : List (List (List (Nat × Nat))) := [
  [[(28,44), (68,84), (108,124)], [(148,158), (182,196), (220,234)]],
  [[(258,274), (298,314), (338,354)], [(378,388), (412,426), (450,464)]]]

private def checkFile (source : Bytes) (windows : List (List (List (Nat × Nat)))) : IO Unit := do
  let scalarLimits : ScalarPage.Limits := ⟨1024, 1024, ⟨48, 1024⟩, 0⟩
  for group in [0, 1] do
    let oracleBatch ← success "checked fixture windows" (scanFileRowGroup {} (oracle source windows) source group)
    let batch ← success "composed scalar scan" (scanFileRowGroup {} (decodeInt32Page scalarLimits) source group)
    assertThat "columns stay in schema order" (batch.columns.map (fun col => col.1.name) ==
      ["required_i32", "optional_i32"])
    assertThat "the scalar adapter agrees with the page-window oracle" (batch.rows == oracleBatch.rows)
    assertThat "twelve oracle rows per group in wire order" (batch.rowCount == 12 && batch.rows ==
      (List.range 12).map fun n => [requiredValue (group * 12 + n), optionalValue (group * 12 + n)])
  expectError "row group out of range" (scanFileRowGroup {} (oracle source windows) source 2) .groupIndex

private def metadataNegatives : IO Unit := do
  let (span, footer) ← success "fixture metadata" (Footer.readFooter {} v2)
  let first :: _ := footer.rowGroups | throw (IO.userError "missing fixture group")
  let [left, right] := first.columns | throw (IO.userError "expected two columns")
  let [root, field, other] := footer.schema | throw (IO.userError "expected two schema leaves")
  let decode := oracle v2 v2Windows
  let scan := scanRowGroup {} decode v2 span.start footer.schema
  let withLeft := fun metadata => scan {first with columns := [{left with metadata}, right]}
  expectError "duplicate column metadata" (scan {first with columns := [left, left]})
    (.columnPath "optional_i32" ["required_i32"])
  expectError "missing column metadata" (scan {first with columns := [left]}) .columnArity
  expectError "reordered metadata" (scan {first with columns := [right, left]})
    (.columnPath "required_i32" ["optional_i32"])
  expectError "nested path" (withLeft {left.metadata with pathInSchema := ["root", "required_i32"]})
    (.columnPath "required_i32" ["root", "required_i32"])
  expectError "wrong physical type" (withLeft {left.metadata with physicalType := .int64})
    (.columnType "required_i32")
  expectError "footer slot count mismatch" (withLeft {left.metadata with numValues := 11})
    (.columnCount "required_i32")
  expectError "unsupported advertised encoding" (withLeft {left.metadata with encodings := [0, 8]})
    (.columnEncoding "required_i32")
  expectError "expected uncompressed column" (withLeft {left.metadata with codec := 1})
    (.columnCodec "required_i32")
  expectError "chunk intersects footer" (withLeft {left.metadata with totalCompressedSize := Int.ofNat span.start})
    (.columnBounds "required_i32")
  expectError "page totals smaller than the footer value count"
    (withLeft {left.metadata with totalCompressedSize := 40}) .pageCount
  expectError "negative row count" (scan {first with numRows := -1}) .rowCount
  expectError "duplicate schema field" (scanRowGroup {} decode v2 span.start [root, field, field] first) .duplicateField
  expectError "repeated schema field" (scanRowGroup {} decode v2 span.start
    [root, {field with repetition := some .repeated}, other] first) .schema
  expectError "row budget before scan" (scanRowGroup {maxRows := 11} decode v2 span.start footer.schema first) .rowLimit
  expectError "cell budget before scan" (scanRowGroup {maxCells := 23} decode v2 span.start footer.schema first) .cellLimit
  expectError "callback slot count" (scanRowGroup {} (fun _ _ _ => .ok []) v2 span.start footer.schema first) .pageCount
  expectError "required callback null" (scanRowGroup {} (fun _ _ _ => .ok [none, none, none, none])
    v2 span.start footer.schema first) .pageNulls
  expectError "V2 callback null count" (scanRowGroup {} (fun _ _ _ => .ok [some 1, some 2, some 3, some 4])
    v2 span.start footer.schema first) .pageNulls
  let zero ← success "zero columns" (scanRowGroup {} decode v2 span.start
    [{root with numChildren := some 0}] {first with numRows := 3, columns := []})
  assertThat "zero columns retain three ordered rows" (zero.columns.isEmpty && zero.rows == [[], [], []])

private def pageNegatives : IO Unit := do
  let (_, footer) ← success "fixture metadata" (Footer.readFooter {} v2)
  let some template := (footer.rowGroups.head?.bind (·.columns.head?)) |
    throw (IO.userError "missing fixture column")
  let run := fun wire =>
    let source := Bytes.ofList ([0,0,0,0] ++ wire)
    let column : Footer.ColumnChunk := {template with metadata :=
      {template.metadata with numValues := 1, dataPageOffset := 4, totalCompressedSize := Int.ofNat wire.length}}
    scanColumn {} (fun _ _ _ => .error "callback unexpectedly called") source source.length
      ⟨"required_i32", .required⟩ 1 column
  expectError "unknown page kind" (run [0x15, 8, 0x15, 0, 0x15, 0, 0]) .unsupportedKind
  expectError "CRC-bearing page" (run [0x15, 8, 0x15, 0, 0x15, 0, 0x15, 0, 0]) .crcUnsupported
  expectError "non-PLAIN data page" (run [0x15, 0, 0x15, 0, 0x15, 0, 0x2c,
    0x15, 2, 0x15, 10, 0x15, 6, 0x15, 6, 0, 0]) .unsupportedPageEncoding

namespace SourceValidation

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open Snapshot.FlatInt32 Snapshot.FlatInt32.Pruning Snapshot.FlatInt32.Pruning.Validation

private def schema : Scan.Schema String Unit :=
  ⟨2, fun i => (if i.val = 0 then "payload" else "number", ())⟩

private def number : Fin schema.width := ⟨1, by decide⟩
private def payload : Fin schema.width := ⟨0, by decide⟩

private def onlyPayload (s : Scan.Schema String Unit) : Scan.Projection s :=
  if h : 0 < s.width then Scan.Projection.ofArray #[⟨0, h⟩] else Scan.Projection.id s

private def replace (bytes : Bytes) (offset : Nat) (byte : UInt8) : Bytes :=
  (Footer.fileBytes bytes 0 offset).append
    ((Bytes.ofList [byte]).append (Footer.fileBytes bytes (offset + 1) bytes.length))

private def expectEqual {α : Type} [DecidableEq α] [Repr α] (label : String)
    (result expected : α) : IO Unit :=
  unless result = expected do
    throw (IO.userError s!"{label}: got {repr result}, expected {repr expected}")

private def expectError {α : Type} (label : String) (result : Except Validation.Error α)
    (expected : Validation.Error) : IO Unit :=
  expectEqual label (result.map fun _ => ()) (.error expected)

private structure Observed where
  batches : List Nat
  names : List String
  rows : List (List (Option Int32))
  termination : Events.Termination ReadError
  deriving DecidableEq

private def expectObservation (label : String) (result expected : Observed) : IO Unit :=
  assertThat label (decide (result = expected))

private def observe (events : Events.EventStream String Cell ReadError) : IO Observed :=
  success "open query" <| events.map fun ⟨s, trace⟩ =>
    ⟨trace.batches.map (·.rowCount), List.ofFn (fun i => (s.kind i).1),
      trace.rows.map List.ofFn, trace.termination⟩

private def payloadRows (values : List Int32) : List (List (Option Int32)) :=
  values.map fun value => [some value]

private def readErrorAt (index : Nat) : ReadError :=
  .decode index (.profile (.page (.header (.missingField 1))))

private def fixture : Bytes :=
  ⟨include_bytes "../../data/parquet-int32-row-group-pruning/nullable.parquet"⟩

private def checkSourceValidation : IO Unit := do
  let checked ← success "validate truthful bounds at admission caps"
    (validate {maxSnapshotBytes := fixture.length, maxGroups := 4} schema fixture number)
  let queries : List (String × Comparison × Int32 × List Nat × List Int32) :=
    [("lt", .lt, 0, [2, 0, 2], [11, 13, 31, 31]),
     ("eq", .eq, -8, [1, 0], [11]),
     ("gt", .gt, 0, [3, 0], [100, 101, 102])]
  for (label, comparison, literal, batches, values) in queries do
    let observed ← observe (checked.scan comparison literal onlyPayload)
    expectObservation label observed ⟨batches, ["payload"], payloadRows values, .eos⟩
    let output := String.intercalate "," ((observed.rows.filterMap fun row => row.head?.join).map toString)
    IO.println s!"source-validation\t{label}\t{output}"
  let zero ← observe (checked.scan .lt 0 fun _ => Scan.Projection.ofArray #[])
  expectObservation "zero-column projection" zero ⟨[2, 0, 2], [], [[], [], [], []], .eos⟩

  -- The first number bound is [7, 11]. All mutations leave the data pages intact.
  let badLower := replace fixture 666 8
  let badUpper := replace fixture 660 10
  expectError "misleading minimum" (validate {} schema badLower number) (.boundsViolation 0 ⟨8, 11⟩)
  expectError "misleading maximum" (validate {} schema badUpper number) (.boundsViolation 0 ⟨7, 10⟩)
  let other ← success "only the selected leaf's claims are checked" (validate {} schema badLower payload)
  expectObservation "selected payload" (← observe (other.scan .gt 99 onlyPayload))
    ⟨[3], ["payload"], payloadRows [100, 101, 102], .eos⟩
  let loose := replace (replace fixture 666 6) 660 12
  let checkedLoose ← success "loose but containing bounds" (validate {} schema loose number)
  expectObservation "loose bounds still prune" (← observe (checkedLoose.scan .lt 0 onlyPayload))
    ⟨[2, 0, 2], ["payload"], payloadRows [11, 13, 31, 31], .eos⟩

  let inexact := replace fixture 670 0x12
  let fallback ← success "inexact bounds" (validate {} schema inexact number)
  expectObservation "keep an inexact group" (← observe (fallback.scan .lt 0 onlyPayload))
    ⟨[0, 2, 0, 2], ["payload"], payloadRows [11, 13, 31, 31], .eos⟩
  expectError "damage in an otherwise skippable group's other column"
    (validate {} schema (replace fixture 4 0) number) (.reader (readErrorAt 0))
  expectError "check a later skippable candidate"
    (validate {} schema (replace fixture 352 0) number) (.reader (readErrorAt 3))
  let allNullDamaged := replace fixture 260 0
  let keepDamaged ← success "missing bounds keep a damaged group" (validate {} schema allNullDamaged number)
  expectObservation "first retained failure includes the original ordinal and prefix"
    (← observe (keepDamaged.scan .lt 0 onlyPayload))
    ⟨[2], ["payload"], payloadRows [11, 13], .readError (readErrorAt 2)⟩

  expectError "snapshot byte admission cap"
    (validate {maxSnapshotBytes := fixture.length - 1} schema fixture number)
    (.snapshotByteLimit (fixture.length - 1) fixture.length)
  expectError "group admission cap" (validate {maxGroups := 3} schema fixture number) (.groupLimit 3 4)
  expectError "same limits apply to the validation decoder"
    (validate {reader.groups.maxRows := 2} schema fixture number) (.reader (.decode 0 (.profile .rowLimit)))

end SourceValidation

public def main : IO Unit := do
  checkFile v1 v1Windows
  checkFile v2 v2Windows
  metadataNegatives
  pageNegatives
  SourceValidation.checkSourceValidation
  Silmaril.Formats.Hive.Manifest.FlatInt32Query.Prepared.runRegression
  Silmaril.Formats.Parquet.FlatColumn.Window.Selective.Tests.run
  Silmaril.Formats.Compression.Lz4Raw.History.Tests.run
  Silmaril.Formats.Compression.Lz4Frame.Linked.Tests.run
  Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress.Tests.run
  Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Tests.run
  Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Tests.run
  Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups.Tests.run
  Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves.Tests.run
  IO.println "Parquet flat scan: 24 PyArrow page windows, scalar-adapter rows, and rejection checks passed"
