module

import Silmaril.Formats.Arrow.Dictionary.File.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.File.Writer.Tests

open Silmaril

private def mixed : Input :=
  ⟨⟨"état", true, -(2^63 : Int), true⟩, [some "é", none, some "", some "雪", some "🧪"],
    [[some 4, some 1, none, some 2, some 0], [], [some 3, some 0, some 1]]⟩

private def required : Input :=
  ⟨⟨"", false, 2^63 - 1, false⟩, [some "x", some "x"], [[some 1, some 0]]⟩

private def emptyDictionary : Input :=
  ⟨⟨"label", true, 0, false⟩, [], [[none, none], []]⟩

private def noRecords : Input :=
  ⟨⟨"label", true, 7, false⟩, [some "unused"], []⟩

private def fixtures : List (String × Input × List Stream.Batch) :=
  [("dictionary-mixed", mixed,
      [⟨[some 4, some 1, none, some 2, some 0], [some "🧪", none, none, some "", some "é"]⟩,
        ⟨[], []⟩, ⟨[some 3, some 0, some 1], [some "雪", some "é", none]⟩]),
    ("dictionary-required", required, [⟨[some 1, some 0], [some "x", some "x"]⟩]),
    ("dictionary-empty", emptyDictionary, [⟨[none, none], [none, none]⟩, ⟨[], []⟩]),
    ("dictionary-no-records", noRecords, [])]

private def check (label : String) (holds : Bool) : IO Unit :=
  unless holds do throw (IO.userError label)

private def write (input : Input) (limits : File.Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"dictionary writer: {repr cause}")

private def openChecked (bytes : KBytes) : IO (File.Index {} bytes) :=
  match File.readIndex {} bytes with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"opening emitted dictionary file: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : File.Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

public def run (directory : Option System.FilePath) : IO Unit := do
  for (name, input, expected) in fixtures do
    let bytes ← write input
    let index ← openChecked bytes
    check s!"{name}: exact schema and base" (index.footer.field == input.field &&
      index.dictionary.toList == input.dictionary && index.base.message.kind == .dictionary input.field.id false &&
      index.footer.dictionary.offset == index.schemaEnd && index.footer.records.length == expected.length)
    check s!"{name}: ordered observation" (index.observe == ⟨expected, none⟩)
    for n in (List.range (expected.length + 1)).reverse do
      check s!"{name}: indexed batch {n}" ((index.readBatchAt n).toOption == some expected[n]?)
    if let some directory := directory then
      IO.FS.writeBinFile (directory / (name ++ ".arrow")) bytes.toByteArray
  let bytes ← write mixed
  let exact ← write mixed { wireBytes := bytes.len }
  check "wire cap includes footer and trailer" (bytes.beq exact)
  expectFailure "aggregate file cap" mixed .wireLimit { wireBytes := bytes.len - 1 }
  expectFailure "positive signed ID overflow" { mixed with field.id := 2^63 } .dictionaryId
  expectFailure "negative signed ID overflow" { mixed with field.id := -(2^63 : Int) - 1 } .dictionaryId
  expectFailure "null index in a required field" { required with batches := [[none]] }
    (.wire (.malformed .batchLayout))
  expectFailure "negative index in second record" { mixed with batches := [[], [some 0, some (-1)]] }
    (.indices 1 (.negativeIndex 1 (-1)))
  expectFailure "index at the dictionary size" { mixed with batches := [[some 5]] }
    (.indices 0 (.indexOutOfBounds 0 5 5))
  expectFailure "an empty dictionary has no valid non-null index" { emptyDictionary with batches := [[some 0]] }
    (.indices 0 (.indexOutOfBounds 0 0 0))
  expectFailure "dictionary entry cap" mixed .entryLimit { entries := 4 }
  expectFailure "record count cap" mixed (.wire (.limit .batches)) { ipc.batches := 2 }
  expectFailure "per-message row cap" mixed (.wire (.limit .rows)) { ipc.rows := 4 }
  expectFailure "aggregate record row cap" mixed (.wire (.limit .totalRows)) { totalRows := 7 }
  expectFailure "field cap" mixed (.wire (.limit .fields)) { ipc.fields := 0 }
  expectFailure "dictionary body cap" mixed (.wire (.limit .bodyBytes)) { ipc.bodyBytes := 31 }
  expectFailure "record body cap" { required with batches := [List.replicate 9 (some 0)] }
    (.wire (.limit .bodyBytes)) { ipc.bodyBytes := 32 }
  expectFailure "metadata cap" mixed (.wire (.limit .metadataBytes)) { ipc.metadataBytes := 183 }
  let emptyBatches := List.replicate 65 []
  let many ← write { noRecords with batches := emptyBatches }
  let index ← openChecked many
  check "many empty record blocks keep their independent ordinals"
    (index.observe == ⟨emptyBatches.map (fun _ => ⟨[], []⟩), none⟩)
  IO.println "Arrow IPC V5 dictionary file writer: checked schema, exact base, ordered indices and input bounds passed"

end Silmaril.Formats.Arrow.Dictionary.File.Writer.Tests
