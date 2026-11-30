module

import Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Delta.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Writer.Tests

open Silmaril

private def mixed : Input :=
  ⟨⟨"état", true, -17, true⟩, [some "old", some "gone", some "retired"],
    [.record [some 0, some 2, none], .dictionary .replace [some "néw"],
      .record [some 0, none], .dictionary .append [none, some "雪"], .record [some 2, some 1, some 0],
      .dictionary .replace [], .record [none]]⟩

private def first : Batch :=
  ⟨[some 0, some 2, none], [some "old", some "retired", none]⟩

private def events : List Event :=
  [.record 0 first, .dictionary .replace [some "néw"], .record 1 ⟨[some 0, none], [some "néw", none]⟩,
    .dictionary .append [none, some "雪"], .record 1 ⟨[some 2, some 1, some 0], [some "雪", none, some "néw"]⟩,
    .dictionary .replace [], .record 2 ⟨[none], [none]⟩]

private def check (label : String) (holds : Bool) : IO Unit :=
  unless holds do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"dictionary replacement writer: {repr cause}")

private def openChecked (bytes : KBytes) : IO Trace :=
  match Replacement.read {} bytes with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening written replacement stream: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def checkFileRefusal : IO Unit := do
  let .ok (base, replacement) := do
    let base ← File.Writer.Internal.dictionaryFrame {} mixed.field.id false mixed.base
    let replacement ← File.Writer.Internal.dictionaryFrame {} mixed.field.id false [some "néw"]
    pure (base, replacement)
    | throw (IO.userError "preparing file replacement refusal")
  let plan := File.Writer.Internal.assembleFrames mixed.field base [replacement] []
  match File.Delta.readIndex {} plan.bytes with
  | .error (.dictionary 1 offset (.message .replacement)) =>
    check "file refusal names the full replacement block" (some offset == plan.footer.deltas.head?.map (·.offset))
  | _ => throw (IO.userError "file reader admitted a full dictionary in a delta slot")

public def run (directory : Option System.FilePath) : IO Unit := do
  let bytes ← write mixed
  let trace ← openChecked bytes
  check "exact generations, typed records and EOS"
    (trace == ⟨mixed.field, some mixed.base, events, .eos (bytes.len - 8)⟩)
  let early ← openChecked (← write { mixed with steps := mixed.steps.take 1 })
  check "replaced entries remain in the first observed batch"
    (early.events == [.record 0 first] && trace.events.take early.events.length == early.events)
  if let some directory := directory then
    IO.FS.writeBinFile (directory / "dictionary-stream-replacement.arrows") bytes.toByteArray

  let bad : Input := { mixed with steps := mixed.steps.take 2 ++ [.record [some 2, none]] }
  expectFailure "valid base index becomes invalid after shrinking replacement" bad
    (.step 3 (.stream (.indexOutOfBounds 0 2 1)))
  let .ok malformed := Internal.assemble {} true bad
    | throw (IO.userError "preparing invalid post-replacement record")
  let stopped ← openChecked malformed
  check "checked reader refuses the same retired index and preserves its prefix"
    (stopped.events == events.take 2 &&
      stopped.termination == .failed 3 896 (.stream (.indexOutOfBounds 0 2 1)))

  let limits : Limits := {
    stream.entries := 3, stream.wireBytes := bytes.len, stream.totalRows := 9, stream.ipc.batches := 4
    updates := 3, decodedEntries := 6, dictionaryWork := 13 }
  let exact ← write mixed limits
  check "active and cumulative budgets accept equality" (bytes.beq exact)
  expectFailure "active entries include the append to the replacement"
    { mixed with steps := (mixed.steps.drop 1).take 2 ++ [.dictionary .append [none, none, none]] }
    (.step 3 (.stream .entryLimit)) { stream.entries := 3 }
  expectFailure "replacement retains earlier decode charges" mixed (.step 4 .decodedEntriesLimit)
    { limits with decodedEntries := 5 }
  expectFailure "empty replacement still charges the old generation" mixed (.step 6 .dictionaryWorkLimit)
    { limits with dictionaryWork := 12 }
  expectFailure "append and replacement share the update cap" mixed (.step 6 .updateLimit)
    { limits with updates := 2 }
  expectFailure "row budget remains cumulative across generations" mixed (.step 7 (.stream .rowLimit))
    { limits with stream.totalRows := 8 }
  expectFailure "record count remains cumulative across generations" mixed (.step 7 (.stream .batchLimit))
    { limits with stream.ipc.batches := 3 }
  expectFailure "wire cap includes the advertised feature and EOS" mixed .wireLimit
    { limits with stream.wireBytes := bytes.len - 1 }
  expectFailure "metadata cap includes the feature vector" { mixed with field.name := "état remplacement" }
    (.encoding (.wire (.limit .metadataBytes))) { stream.ipc.metadataBytes := 215 }
  expectFailure "body cap" mixed (.encoding (.wire (.limit .bodyBytes))) { stream.ipc.bodyBytes := 39 }
  expectFailure "required field cannot contain a null index" { mixed with field.nullable := false }
    (.encoding (.wire (.malformed .batchLayout)))

  let appendOnly : Input := { mixed with steps := [.record first.indices, .dictionary .append [some "new"],
    .record [some 3]] }
  let appendOnlyBytes ← write appendOnly
  let .ok oldBytes := Delta.Writer.emit {} ⟨mixed.field, mixed.base,
      [.record first.indices, .append [some "new"], .record [some 3]]⟩
    | throw (IO.userError "append-only writer refused shared input")
  check "streams without replacements preserve the old bytes" (appendOnlyBytes.beq oldBytes)
  check "append-only reader refuses the replacement feature"
    (match Delta.read {} bytes with | .error (.schema (.unsupported .schemaFeatures)) => true | _ => false)
  checkFileRefusal
  IO.println "Arrow IPC V5 replacement stream writer: exact generations, earlier batches and cumulative bounds passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Writer.Tests
