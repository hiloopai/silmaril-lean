module

import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Writer.Tests

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.Tests

open Signed.Writer (RecordColumn)
open Values.Writer (Input observeBase reference)

private def numericField : Field := ⟨"amount", true, 0, false⟩
private def numericIndex : DictionaryIndexType := ⟨.i8, false⟩
private def cycles {α : Type} (pattern : List α) : List α := (List.replicate 8 pattern).flatten

private def input := Values.Lz4.Writer.Tests.input

private def check (label : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) (policy : Policy := .uniformRuns) : IO KBytes :=
  match emit limits policy input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"typed ZSTD stream writer: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error) (limits : Limits := {}) : IO Unit :=
  match emit limits .uniformRuns input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def observe (wire : KBytes) (limits : Limits) : IO Trace :=
  match Zstd.read limits wire with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening typed ZSTD stream: {repr cause}")

private def replaceFirst (column : Nat) (value : RecordColumn) : Input :=
  { input with records := [(input.records.headD []).set column value] }

public def run (directory : Option System.FilePath) : IO Unit := do
  let wire ← write input
  let tight : Limits := {
    typed.work := 2607
    typed.stream := {
      entries := 8
      totalRows := 32
      wireBytes := wire.len
      ipc := { fields := 4, batches := 2, rows := 32, bodyBytes := 392 } }
    body := {
      observation := { totalRows := 40, totalCells := 136 }
      schemaNameBytes := 20
      bufferBytes := 141
      compressedBytes := 26
      expandedBytes := 582
      zstdWindow := 128
      blocks := 2
      historyWork := 0
      entropyWork := 0
      commandsPerBlock := 0 }
    physicalBytes := 520 }
  let exact ← write input tight
  check "exact stream, codec and work limits" (wire.beq exact)
  let .ok (_, true, fields) := Stream.Internal.openWith (Zstd.Internal.readNormalizedSchema tight.body.schemaNameBytes)
      tight.typed.stream exact
    | throw (IO.userError "COMPRESSED_BODY must be advertised")
  let some batches := reference input | throw (IO.userError "reference typed expansion")
  let bases := input.bases.reverse.map observeBase
  let trace ← observe exact tight
  check "public compressed reader recovers exact fields, bases, records and EOS"
    (fields == input.fields && trace == ⟨input.fields, bases, batches, .eos (exact.len - 8)⟩)
  let .dictionary intIndices intValues := (trace.batches.headD [])[1]?.getD (.plain [])
    | throw (IO.userError "numeric dictionary column")
  let .dictionary nameIndices nameValues := (trace.batches.headD [])[3]?.getD (.plain [])
    | throw (IO.userError "string dictionary column")
  check "null index and live selections of nulls preserve original validity"
    (intIndices[1]? == some (some 1) && intIndices[2]? == some none &&
      intValues.cells[1]? == some none && intValues.cells[2]? == some none &&
      nameIndices[0]? == some (some 1) && nameValues.cells[0]? == some none)
  let literal ← write input {} .literal
  check "the literal policy has identical typed output and a larger wire extent"
    (exact.len < literal.len && (← observe literal {}) == { trace with termination := .eos (literal.len - 8) })

  for width in [IndexWidth.i8, .i16, .i32, .i64] do
    for signed in [false, true] do
      let base := Arrow.Writer.ColumnValues.int32 [some (-2147483648), none, some 2147483647, some (-7)]
      let columns := input.columns.set 1 (.dictionary numericField .int32 ⟨width, signed⟩ base)
      let variant := { input with columns }
      let decoded ← observe (← write variant) {}
      check "dictionary index width and signedness through public readback"
        (decoded.fields == variant.fields && decoded.batches == batches)
  expectFailure "base order must be a permutation" { input with baseOrder := [1, 1] }
    (.typed (.shape (.shape .baseOrder)))

  let longBase := List.replicate 257 (some (0 : Int32))
  let tooWide := { (replaceFirst 1 (.indices (cycles [some 256, some 1, none, some 2]))) with
    columns := input.columns.set 1 (.dictionary numericField .int32 numericIndex (.int32 longBase)) }
  expectFailure "UInt8 must reject a live index outside the wire width despite the longer base"
    tooWide (.typed (.indexWidth 2 1 0 0 numericIndex 256))
  expectFailure "live representable index outside its own base"
    (replaceFirst 1 (.indices (cycles [some 4, some 1, none, some 2])))
    (.typed (.shape (.index 2 1 0 (.outOfBounds 0 4 4))))
  expectFailure "a required dictionary field rejects null indices"
    (replaceFirst 3 (.indices (cycles [none, some 0, some 2, some 3])))
    (.typed (.shape Signed.Writer.Internal.layoutError))
  expectFailure "all columns require equal row counts" (replaceFirst 2 (.int32 []))
    (.typed (.shape Signed.Writer.Internal.layoutError))
  expectFailure "schema type and base type must match"
    { input with columns := input.columns.set 1 (.dictionary numericField .int32 numericIndex (.utf8 [])) }
    (.typed (.baseType 0 .int32 .utf8))

  expectFailure "exact cumulative physical cap" input (.limit 3 .physicalBytes 16 15)
    { tight with physicalBytes := 519 }
  expectFailure "exact cumulative expansion cap" input (.limit 3 .expandedBytes 4 3)
    { tight with body.expandedBytes := 581 }
  expectFailure "exact cumulative wire cap" input (.limit 3 .wireBytes 352 351)
    { tight with typed.stream.wireBytes := wire.len - 1 }
  expectFailure "exact cumulative work cap" input (.limit 3 .work 357 356)
    { tight with typed.work := 2606 }
  expectFailure "exact aggregate compressed payload cap" input (.buffer 2 (.limit 6 .compressedBytes 13 12))
    { tight with body.compressedBytes := 25 }
  expectFailure "exact aggregate ZSTD block cap" input (.buffer 2 (.limit 6 .blocks 1 0))
    { tight with body.blocks := 1 }
  expectFailure "exact ZSTD window cap" input (.buffer 0 (.limit 2 .window 128 127))
    { tight with body.zstdWindow := 127 }
  expectFailure "exact buffer materialization cap" input (.buffer 0 (.limit 2 .bufferBytes 141 140))
    { tight with body.bufferBytes := 140 }
  expectFailure "exact schema name bytes" input (.limit 0 .schemaNameBytes 20 19)
    { tight with body.schemaNameBytes := 19 }
  expectFailure "codec rows debit both bases" input (.limit 2 .codecRows 32 31)
    { tight with body.observation.totalRows := 39 }
  expectFailure "codec cells debit both bases" input (.limit 2 .codecCells 128 127)
    { tight with body.observation.totalCells := 135 }

  if let some path := directory then
    IO.FS.createDirAll path
    IO.FS.writeBinFile (path / "typed-zstd-stream-writer.arrows") exact.toByteArray
  IO.println "Arrow IPC typed ZSTD stream writer: compressed bases and records, null routes and preflight passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.Tests
