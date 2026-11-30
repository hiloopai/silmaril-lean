module

import Silmaril.Formats.Arrow.Dictionary.Stream.Two.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Two.Writer.Tests

private def mixed : Input :=
  ⟨(⟨"étiquette", true, -13, true⟩, ⟨"place", true, 42, false⟩),
    ([some "é", none, some "", some "🧪"], [some "雪", some "東京"]),
    [([some 3, none, some 1, some 2], [some 1, some 0, none, some 1]),
      ([], []), ([some 0, some 3], [none, some 0])], .first⟩

private def batches : List Batch :=
  [(⟨[some 3, none, some 1, some 2], [some "🧪", none, none, some ""]⟩,
    ⟨[some 1, some 0, none, some 1], [some "東京", some "雪", none, some "東京"]⟩),
   (⟨[], []⟩, ⟨[], []⟩),
   (⟨[some 0, some 3], [some "é", some "🧪"]⟩, ⟨[none, some 0], [none, some "雪"]⟩)]

private def emptyBase : Input :=
  ⟨(⟨"", true, 0, false⟩, ⟨"required", false, 1, false⟩),
    ([], [some "x"]), [([none, none], [some 0, some 0]), ([], [])], .second⟩

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"two-dictionary stream writer: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def checkTrace (label : String) (input : Input) (batches : List Batch)
    (bytes : KBytes) (limits : Limits := {}) : IO Unit :=
  match Two.read limits bytes with
  | .error cause => throw (IO.userError s!"{label}: opening two-dictionary stream: {repr cause}")
  | .ok trace => check label
    (trace == ⟨input.fields, (some input.bases.1, some input.bases.2), batches, .eos (bytes.len - 8)⟩)

private def save (directory : Option System.FilePath) (name : String) (bytes : KBytes) : IO Unit := do
  if let some path := directory then
    IO.FS.writeBinFile (path / (name ++ ".arrows")) bytes.toByteArray

public def run (directory : Option System.FilePath) : IO Unit := do
  let bytes ← write mixed
  checkTrace "typed round-trip with first schema base first" mixed batches bytes
  save directory "dictionary-stream-two-first" bytes
  let reversed := { mixed with firstBase := .second }
  let flipped ← write reversed
  checkTrace "typed round-trip with second schema base first" reversed batches flipped
  check "choosing the other first base changes wire order" (bytes.len == flipped.len && !bytes.beq flipped)
  save directory "dictionary-stream-two-second" flipped

  let empty ← write emptyBase
  checkTrace "empty base with all-null indices and a required column" emptyBase
    [(⟨[none, none], [none, none]⟩, ⟨[some 0, some 0], [some "x", some "x"]⟩), (⟨[], []⟩, ⟨[], []⟩)]
    empty
  save directory "dictionary-stream-two-empty-base" empty
  let noRecords := { mixed with bases := ([], []), records := [] }
  let noRecordLimits : Limits := { entries := 0, totalRows := 0, ipc.batches := 0 }
  let emptyRecords ← write noRecords noRecordLimits
  checkTrace "both bases are present with zero entries and no records" noRecords [] emptyRecords noRecordLimits
  check "single-ID readers refuse two-field writer output"
    (!(Stream.read {} bytes).isOk && !(Stream.Delta.read {} bytes).isOk &&
      !(Stream.Replacement.read {} bytes).isOk)

  let exact : Limits := {
    entries := 6, totalRows := 6, wireBytes := bytes.len, ipc := { fields := 2, batches := 3 } }
  check "shared caps admit equality" (bytes.beq (← write mixed exact))
  check "shared caps admit equality in either base order" (flipped.beq (← write reversed exact))
  expectFailure "duplicate dictionary IDs"
    { mixed with fields := (mixed.fields.1, { mixed.fields.2 with id := mixed.fields.1.id }) }
    (.duplicateId (-13))
  expectFailure "dictionary IDs must fit signed 64 bits"
    { mixed with fields := (mixed.fields.1, { mixed.fields.2 with id := 2^63 }) }
    (.encoding .dictionaryId)
  expectFailure "second base cannot borrow an entry beyond the shared cap" reversed (.encoding .entryLimit)
    { exact with entries := 5 }
  expectFailure "field count cap" mixed (.encoding (.wire (.limit .fields)))
    { exact with ipc.fields := 1 }
  expectFailure "schema metadata cap" mixed (.encoding (.wire (.limit .metadataBytes)))
    { exact with ipc.metadataBytes := 300 }
  expectFailure "per-message body cap" mixed (.encoding (.wire (.limit .bodyBytes)))
    { exact with ipc.bodyBytes := 31 }
  expectFailure "per-message row cap" mixed (.encoding (.wire (.limit .rows)))
    { exact with ipc.rows := 3 }
  expectFailure "wire cap includes Schema, both bases, records and EOS" mixed .wireLimit
    { exact with wireBytes := bytes.len - 1 }
  expectFailure "empty record consumes a batch slot" mixed (.encoding (.wire (.limit .batches)))
    { exact with ipc.batches := 2 }
  expectFailure "rows accumulate across records" mixed (.encoding (.wire (.limit .totalRows)))
    { exact with totalRows := 5 }
  expectFailure "record columns require equal lengths" { mixed with records := [([some 0], [])] }
    (.encoding (.wire (.malformed .batchLayout)))
  expectFailure "required column refuses a null index"
    { mixed with fields := (mixed.fields.1, { mixed.fields.2 with nullable := false }) }
    (.encoding (.wire (.malformed .batchLayout)))
  expectFailure "right column cannot use an entry of the longer left base"
    { reversed with records := [([some 2], [some 2])] }
    (.recordIndex 2 42 (.indexOutOfBounds 0 2 2))
  expectFailure "negative index gives the left ID and late record and row"
    { mixed with records := mixed.records.take 2 ++ [([some 0, some (-1)], [some 0, some 1])] }
    (.recordIndex 4 (-13) (.negativeIndex 1 (-1)))
  expectFailure "non-null index into an empty base"
    { emptyBase with records := [([some 0], [some 0])] }
    (.recordIndex 2 0 (.indexOutOfBounds 0 0 0))
  IO.println "Arrow IPC V5 two-dictionary stream writer: both base orders, ordered typed readback, limits and strict readers passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Two.Writer.Tests
