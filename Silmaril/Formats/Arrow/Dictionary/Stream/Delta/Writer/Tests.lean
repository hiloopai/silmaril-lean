module

import Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Writer.Tests

open Silmaril

private def mixed : Input :=
  ⟨⟨"état", true, -13, true⟩, [some "é", none],
    [.record [some 0, some 1, none], .append [some "", some "雪"],
      .record [some 3, some 2, some 1], .append [none, some "🧪"],
      .record [], .record [some 5, some 4, some 0]]⟩

private def first : Batch := ⟨[some 0, some 1, none], [some "é", none, none]⟩

private def emptyBase : Input :=
  ⟨⟨"label", true, 0, false⟩, [],
    [.record [none], .append [], .record [], .append [none, some "雪"], .record [some 1, some 0]]⟩

private def fixtures : List (String × Input × List Event) :=
  [("dictionary-stream-interleaved", mixed,
      [.record first, .append [some "", some "雪"],
        .record ⟨[some 3, some 2, some 1], [some "雪", some "", none]⟩,
        .append [none, some "🧪"], .record ⟨[], []⟩,
        .record ⟨[some 5, some 4, some 0], [some "🧪", none, some "é"]⟩]),
    ("dictionary-stream-empty-base", emptyBase,
      [.record ⟨[none], [none]⟩, .append [], .record ⟨[], []⟩, .append [none, some "雪"],
        .record ⟨[some 1, some 0], [some "雪", none]⟩])]

private def check (label : String) (holds : Bool) : IO Unit :=
  unless holds do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"dictionary stream writer: {repr cause}")

private def openChecked (bytes : KBytes) : IO Trace :=
  match Delta.read {} bytes with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening written dictionary stream: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

public def run (directory : Option System.FilePath) : IO Unit := do
  for (name, input, events) in fixtures do
    let bytes ← write input
    let trace ← openChecked bytes
    check s!"{name}: field, base, ordered steps and exact EOS"
      (trace.field == input.field && trace.base == some input.base &&
        trace.events == events && trace.termination == .eos (bytes.len - 8))
    if let some directory := directory then
      IO.FS.writeBinFile (directory / (name ++ ".arrows")) bytes.toByteArray

  let bytes ← write mixed
  let extended ← openChecked bytes
  let prefixBytes ← write { mixed with steps := mixed.steps.take 1 } { deltas := 0 }
  let early ← openChecked prefixBytes
  check "later appends leave the earlier typed batch unchanged"
    (early.events == [.record first] && extended.events.take early.events.length == early.events)
  let .ok strictPrefix := Stream.read {} prefixBytes
    | throw (IO.userError "strict reader refused the base-only writer output")
  check "strict reader reads base-only output"
    (strictPrefix.dictionary == some mixed.base && strictPrefix.batches == [first] &&
      strictPrefix.termination == .eos (prefixBytes.len - 8))
  let .ok strictFull := Stream.read {} bytes
    | throw (IO.userError "strict reader refused the stream schema")
  check "strict reader refuses the first delta after the first record"
    (strictFull.batches == [first] && strictFull.termination == .failed 2 (prefixBytes.len - 8) .delta)

  let exactLimits : Limits := {
    stream.entries := 6, stream.totalRows := 9, stream.wireBytes := bytes.len, stream.ipc.batches := 4
    deltas := 2, dictionaryWork := 12 }
  let exact ← write mixed exactLimits
  check "all stream caps accept equality" (bytes.beq exact)
  expectFailure "a future entry is unavailable at an earlier step"
    { mixed with steps := .record [some 2] :: mixed.steps.drop 1 }
    (.step 1 (.stream (.indexOutOfBounds 0 2 2)))
  expectFailure "negative index counts the base and completed append"
    { mixed with steps := [.append [some "new"], .record [some 0, some (-1)]] }
    (.step 2 (.stream (.negativeIndex 1 (-1))))
  expectFailure "required field cannot contain a null index" { mixed with field.nullable := false }
    (.encoding (.wire (.malformed .batchLayout)))
  expectFailure "signed dictionary ID overflow" { mixed with field.id := 2^63 }
    (.encoding .dictionaryId)
  expectFailure "wire cap includes Schema and EOS" mixed .wireLimit
    { exactLimits with stream.wireBytes := bytes.len - 1 }
  expectFailure "delta count cap" mixed (.step 4 .deltaLimit) { exactLimits with deltas := 1 }
  expectFailure "record count includes the empty batch" mixed (.step 6 (.stream .batchLimit))
    { exactLimits with stream.ipc.batches := 3 }
  expectFailure "stream row cap" mixed (.step 6 (.stream .rowLimit))
    { exactLimits with stream.totalRows := 8 }
  expectFailure "cumulative dictionary entries" mixed (.step 4 (.stream .entryLimit))
    { exactLimits with stream.entries := 5 }
  expectFailure "cumulative dictionary work" mixed (.step 4 .dictionaryWorkLimit)
    { exactLimits with dictionaryWork := 11 }
  expectFailure "base is charged even with no steps" { mixed with steps := [] } (.step 0 .dictionaryWorkLimit)
    { dictionaryWork := 1 }
  expectFailure "empty append charges the current dictionary"
    { mixed with steps := [.append []] } (.step 1 .dictionaryWorkLimit) { dictionaryWork := 3 }
  expectFailure "metadata cap" mixed (.encoding (.wire (.limit .metadataBytes)))
    { stream.ipc.metadataBytes := 207 }
  expectFailure "body cap" mixed (.encoding (.wire (.limit .bodyBytes))) { stream.ipc.bodyBytes := 31 }

  let empty ← write { emptyBase with steps := [] }
  let trace ← openChecked empty
  check "stream with no steps still has a present empty base"
    (trace.base == some [] && trace.events.isEmpty && trace.termination == .eos (empty.len - 8))
  IO.println "Arrow IPC V5 dictionary stream writer: interleaved typed events, earlier lookups and limits passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Writer.Tests
