module

import Silmaril.Formats.Arrow.Dictionary.File.Delta.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.File.Delta.Writer.Tests

open Silmaril

private def mixed : Input :=
  ⟨⟨"état", true, -11, true⟩, [some "é", none],
    [[some "", some "雪"], [none, some "🧪"]],
    [[some 5, some 4, none, some 2, some 0], [], [some 3, some 1, some 5]]⟩

private def emptyBase : Input :=
  ⟨⟨"label", true, 7, false⟩, [], [[], [none, some "雪"]], [[some 0, none, some 1], []]⟩

private def emptyDictionary : Input :=
  ⟨⟨"label", true, 0, false⟩, [], [[], []], [[none], []]⟩

private def fixtures : List (String × Input × List Stream.Batch) :=
  [("dictionary-delta-mixed", mixed,
      [⟨[some 5, some 4, none, some 2, some 0], [some "🧪", none, none, some "", some "é"]⟩,
        ⟨[], []⟩, ⟨[some 3, some 1, some 5], [some "雪", none, some "🧪"]⟩]),
    ("dictionary-delta-empty-base", emptyBase,
      [⟨[some 0, none, some 1], [none, none, some "雪"]⟩, ⟨[], []⟩]),
    ("dictionary-delta-empty", emptyDictionary, [⟨[none], [none]⟩, ⟨[], []⟩])]

private def check (label : String) (holds : Bool) : IO Unit :=
  unless holds do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"delta dictionary writer: {repr cause}")

private def openChecked (bytes : KBytes) : IO (Index {} bytes) :=
  match readIndex {} bytes with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"opening emitted delta dictionary file: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

public def run (directory : Option System.FilePath) : IO Unit := do
  for (name, input, expected) in fixtures do
    let bytes ← write input
    let index ← openChecked bytes
    check s!"{name}: exact schema, base and final dictionary"
      (index.footer.field == input.field && index.base.block.message.kind == .dictionary input.field.id false &&
        index.base.block.message.metadata.rowCount == input.base.length &&
        index.dictionary.toList == input.dictionary)
    check s!"{name}: every ordered delta has the declared ID and length"
      (index.deltas.map (·.block.message.kind) == input.deltas.map (fun _ => .dictionary input.field.id true) &&
        index.deltas.map (·.block.message.metadata.rowCount) == input.deltas.map List.length)
    check s!"{name}: ordered observation" (index.observe == ⟨expected, none⟩)
    for n in (List.range (expected.length + 1)).reverse do
      check s!"{name}: indexed batch {n}" ((index.readBatchAt n).toOption == some expected[n]?)
    if let some directory := directory then
      IO.FS.writeBinFile (directory / (name ++ ".arrow")) bytes.toByteArray

  let bytes ← write mixed
  let index ← openChecked bytes
  check "footer keeps dictionary and record frame extents in their respective order"
    (index.footer.base == ⟨200, 216, 32⟩ &&
      index.footer.deltas == [⟨448, 216, 32⟩, ⟨696, 216, 32⟩] &&
      index.footer.records == [⟨944, 160, 32⟩, ⟨1136, 160, 0⟩, ⟨1296, 160, 24⟩] &&
      index.span.start == 1488)
  match File.readIndex {} bytes with
  | .error (.footer (.unsupported .dictionary)) => pure ()
  | _ => throw (IO.userError "strict reader admitted a dictionary file with deltas")

  let limits : Limits := {
    file.entries := 6, file.totalRows := 8, file.wireBytes := bytes.len
    deltas := 2, dictionaryBytes := 96, dictionaryWork := 12 }
  let exact ← write mixed limits
  check "all cumulative and file bounds accept equality" (bytes.beq exact)
  expectFailure "delta count cap" mixed .deltaLimit { limits with deltas := 1 }
  expectFailure "cumulative dictionary body cap" mixed (.dictionary 2 .dictionaryBytesLimit)
    { limits with dictionaryBytes := 95 }
  expectFailure "cumulative dictionary entries" mixed (.dictionary 2 (.message .entryLimit))
    { limits with file.entries := 5 }
  expectFailure "cumulative dictionary work" mixed (.dictionary 2 .dictionaryWorkLimit)
    { limits with dictionaryWork := 11 }
  expectFailure "empty delta still charges the accumulated dictionary size"
    { mixed with deltas := [[], []], batches := [] } (.dictionary 2 .dictionaryWorkLimit)
    { dictionaryWork := 5 }
  expectFailure "wire cap includes every delta and the footer" mixed (.file .wireLimit)
    { limits with file.wireBytes := bytes.len - 1 }
  expectFailure "record row cap remains separate" mixed (.file (.wire (.limit .totalRows)))
    { limits with file.totalRows := 7 }
  expectFailure "metadata cap covers both footer vectors" mixed (.file (.wire (.limit .metadataBytes)))
    { limits with file.ipc.metadataBytes := index.span.length - 1 }
  expectFailure "required field cannot contain a null index" { mixed with field.nullable := false }
    (.file (.wire (.malformed .batchLayout)))
  expectFailure "second batch reports its negative index" { mixed with batches := [[], [some (-1)]] }
    (.file (.indices 1 (.negativeIndex 0 (-1))))
  expectFailure "index at the final dictionary size" { mixed with batches := [[some 6]] }
    (.file (.indices 0 (.indexOutOfBounds 0 6 6)))
  let baseOnly : Input := { mixed with deltas := [], batches := [[some 1], []] }
  let withoutDeltas ← write baseOnly { deltas := 0 }
  let .ok strict := File.Writer.emit {} ⟨baseOnly.field, baseOnly.base, baseOnly.batches⟩
    | throw (IO.userError "single-base writer refused the shared input")
  check "zero deltas preserve the strict writer's bytes" (withoutDeltas.beq strict)
  let noRecords ← write { mixed with batches := [] } { file.ipc.batches := 0, file.totalRows := 0 }
  let noRecordsIndex ← openChecked noRecords
  check "a file with zero records still contains the base and both deltas"
    (noRecordsIndex.footer.deltas.length == 2 && noRecordsIndex.dictionary.toList == mixed.dictionary &&
      noRecordsIndex.observe == ⟨[], none⟩)
  IO.println "Arrow IPC V5 dictionary delta writer: footer order, final indexed lookup and cumulative bounds passed"

end Silmaril.Formats.Arrow.Dictionary.File.Delta.Writer.Tests
