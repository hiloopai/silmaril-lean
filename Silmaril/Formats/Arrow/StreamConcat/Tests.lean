module

public import Silmaril.Prelude.Bytes.Defs
import Silmaril.Formats.Arrow.StreamConcat.Defs

namespace Silmaril.Formats.Arrow.StreamConcat.Tests

private def require (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

private def get {α ε : Type} [Repr ε] (label : String) (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError s!"{label}: {repr cause}")

private def expectError (label : String) (result : Except StreamConcat.Error KBytes)
    (cause : StreamConcat.Error) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"{label}: expected a refusal")
  | .error actual => require s!"{label}: {repr actual}" (actual == cause)

public def run (left right : KBytes) (output : Option System.FilePath) : IO Unit := do
  let first ← get "left source" (readRows {} left)
  let second ← get "right source" (readRows {} right)
  let fields := first.fields
  let expected : ObservedStream := ⟨fields, first.batches ++ second.batches⟩
  require "source batch counts" (expected.batches.map List.length == [4, 0, 1, 1, 2, 0, 1])
  let wire ← get "concatenate flat streams" (StreamConcat.concat {} left right)
  let work := StreamConcat.structuralWork 2 7 9 + wire.len
  let exact : StreamConcat.Limits :=
    { left.bytes := left.len, right.bytes := right.len, outputBytes := wire.len, work
      output := { ipc := { batches := 7, fields := 2, rows := 4 }, totalRows := 9, totalCells := 18 } }
  let admitted ← get "exact whole-stream limits" (StreamConcat.concat exact left right)
  require "exact limit parity" (admitted.toList == wire.toList)
  let decoded ← get "concatenated batches" (readRows exact.output admitted)
  require "ordered schema, batches and nullable rows" (decide (decoded = expected))
  let .ok .eos := readEnvelope exact.output.ipc wire (wire.len - 8)
    | throw (IO.userError "expected EOS at the exact output end")
  expectError "aggregate row limit" (StreamConcat.concat {exact with output.totalRows := 8} left right)
    (.output (.limit .totalRows))
  expectError "aggregate cell limit" (StreamConcat.concat {exact with output.totalCells := 17} left right)
    (.output (.limit .totalCells))
  expectError "aggregate batch limit" (StreamConcat.concat {exact with output.ipc.batches := 6} left right)
    (.output (.limit .batches))
  expectError "aggregate byte limit" (StreamConcat.concat {exact with outputBytes := wire.len - 1} left right)
    (.outputBytes (wire.len - 1) wire.len)
  expectError "aggregate work limit" (StreamConcat.concat {exact with work := work - 1} left right)
    (.work (work - 1) work)
  expectError "independent right source byte limit"
    (StreamConcat.concat {exact with right.bytes := right.len - 1} left right) (.right .bytes)
  let truncated := right.slice 0 (right.len - 8)
  expectError "right source missing EOS" (StreamConcat.concat {} left truncated)
    (.right (.ipc (.malformed .truncated)))
  expectError "right source trailing octet" (StreamConcat.concat {} left (right ++ .leaf 1 0))
    (.right (.ipc (.malformed .trailingBytes)))
  expectError "left refusal precedes right refusal"
    (StreamConcat.concat {} (left ++ .leaf 1 0) truncated) (.left (.ipc (.malformed .trailingBytes)))

  let swapped ← get "reordered schema-only source" (StreamWriter.emit {} fields.reverse [])
  expectError "field order is part of the schema" (StreamConcat.concat {} left swapped) .schemaMismatch
  let required := fields.map fun f => { f with nullable := false }
  let changed ← get "required schema-only source" (StreamWriter.emit {} required [])
  expectError "nullability is part of the schema" (StreamConcat.concat {} left changed) .schemaMismatch

  let empty ← get "schema-only source" (StreamWriter.emit {} fields [])
  let zero ← get "explicit zero-row batch" (Writer.packRows fields [])
  let oneEmpty ← get "zero-row source" (StreamWriter.emit {} fields [zero])
  let noRecords ← get "two empty streams" (StreamConcat.concat {} empty empty)
  let emptyRows ← get "no-record readback" (readRows {} noRecords)
  require "schema-only result retains the schema" (decide (emptyRows = ⟨fields, []⟩))
  let oneBatch ← get "schema-only left source" (StreamConcat.concat {} empty oneEmpty)
  let oneBatchRows ← get "explicit zero-row readback" (readRows {} oneBatch)
  require "an explicit empty batch survives" (decide (oneBatchRows = ⟨fields, [[]]⟩))

  let zeroWidth ← get "zero-column source" (StreamWriter.emit {} [] [⟨2, []⟩])
  let widthResult ← get "zero-column concat" (StreamConcat.concat {} zeroWidth zeroWidth)
  let widthRows ← get "zero-column readback" (readRows {} widthResult)
  require "zero-column rows count and keep their batches" (decide (widthRows = ⟨[], [[[], []], [[], []]]⟩))

  if let some folder := output then
    IO.FS.writeBinFile (folder / "stream-concat.arrows") admitted.toByteArray
  IO.println "Arrow IPC stream concat: ordered nullable batches, exact EOS, independent refusals and aggregate limits passed"

end Silmaril.Formats.Arrow.StreamConcat.Tests
