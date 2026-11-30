module

import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Tests

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.Tests

open Signed.Writer (RecordColumn)

private def numericIndex : DictionaryIndexType := ⟨.i8, false⟩

private def first : List RecordColumn :=
  [.utf8 [some "α", some "", none, some "old"], .indices [some 2, some 1, none, some 0],
   .int32 [some (-1), none, some 0, some 1], .indices [some 1, some 2, some 0, some 1]]

private def second : List RecordColumn :=
  [.utf8 [none, some "β"], .indices [some 0, some 1],
   .int32 [some (-2), some 7], .indices [some 2, some 1]]

private def input : Input :=
  ⟨[.plain ⟨"label", true, .utf8⟩,
    .dictionary ⟨"amount", true, 0, false⟩ .int32 numericIndex (.int32 [some (-2147483648), none, some 7]),
    .plain ⟨"count", true, .int32⟩,
    .dictionary ⟨"name", false, 1, false⟩ .utf8 ⟨.i16, true⟩ (.utf8 [some "é", none, some "old"])],
   [1, 0], [.record first,
    .dictionary 0 .replace (.int32 [some 2147483647, none]), .record second,
    .dictionary 1 .replace (.utf8 [some "雪", none]),
    .record [.utf8 [some "δ", some ""], .indices [some 1, some 0],
      .int32 [some 9, some 0], .indices [some 0, some 1]],
    .dictionary 0 .append (.int32 [some (-7)]),
    .record [.utf8 [some "next", none], .indices [some 2, some 1],
      .int32 [some 5, none], .indices [some 1, some 0]],
    .dictionary 0 .replace (.int32 []),
    .record [.utf8 [none], .indices [none], .int32 [some 0], .indices [some 0]]]⟩

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (supplied : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits supplied with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"typed replacement stream writer: {repr cause}")

private def expectFailure (label : String) (supplied : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits supplied with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def observe (bytes : KBytes) (limits : Limits) : IO Trace :=
  match Replacement.read limits bytes with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening emitted typed replacement stream: {repr cause}")

public def run (directory : Option System.FilePath) : IO Unit := do
  let bytes ← write input
  let exact : Limits := {
    updates := 4, decodedEntries := 11, generations := 2
    many := { work := 518, stream := {
      wireBytes := bytes.len, entries := 6, totalRows := 11,
      ipc := { fields := 4, batches := 5, rows := 4, bodyBytes := 96 } } } }
  let capped ← write input exact
  check "exact wire, work, active entries, cumulative decode and record caps" (bytes.beq capped)
  let trace ← observe capped exact
  let expected := _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Tests.expected
  check "literal original typed updates and per-ID generations agree with the PyArrow producer"
    (trace == { expected with bases := expected.bases.reverse, termination := .eos (capped.len - 8) })
  let early ← write { input with steps := [.record first] } exact
  check "adding replacements changes the feature without changing the earlier batch"
    ((← observe early exact) == { trace with
      advertised := false
      events := trace.events.take 1
      termination := .eos (early.len - 8) })
  let permuted ← write { input with baseOrder := [0, 1] } exact
  check "generation tags stay in schema order under either base order"
    ((← observe permuted exact) == { trace with bases := trace.bases.reverse })

  let appendOnly ← write { input with steps := [.record first, .dictionary 0 .append (.int32 [some (-7)])] }
  let oldInput : Delta.Writer.Input :=
    ⟨input.columns, input.baseOrder, [.record first, .append 0 (.int32 [some (-7)])]⟩
  check "an append-only input uses the original bytes and advertises no replacement"
    (match Delta.Writer.emit {} oldInput with
     | .ok older => older.beq appendOnly
     | .error _ => false)
  check "append-only replacement writer output remains readable without a feature"
    ((← observe appendOnly {}).advertised == false)

  expectFailure "the first record after the numeric shrink refuses a retired index"
    { input with steps := (input.steps.take 2) ++ [.record (second.set 1 (.indices [some 2, some 1]))] }
    (.baseOrRecord (.shape (.index 4 1 0 (.outOfBounds 0 2 2))))
  expectFailure "wrong typed replacement under a declared UTF-8 ID"
    { input with steps := (input.steps.take 3) ++ [.dictionary 1 .replace (.int32 [none])] }
    (.updateType 5 1 .utf8 .int32)
  expectFailure "wire width is checked even when the replacement contains the requested slot"
    { input with steps := [.dictionary 0 .replace (.int32 (List.replicate 257 (some 0))),
      .record (second.set 1 (.indices [some 256, some 1]))] } (.baseOrRecord (.indexWidth 3 1 0 0 numericIndex 256))
  expectFailure "required index can select a null dictionary cell, but cannot itself be null"
    { input with steps := [.record (first.set 3 (.indices [none, some 2, some 0, some 1]))] }
    (.baseOrRecord (.shape Signed.Writer.Internal.layoutError))
  expectFailure "the initial bases share the cumulative decode allowance" input .baseDecodeLimit
    { exact with decodedEntries := 5 }
  expectFailure "replacement never returns decode credits" input
    (.update 7 (.values 0 .decodedEntriesLimit)) { exact with decodedEntries := 10 }
  expectFailure "generation cap is per ID and does not advance for append" input
    (.update 9 (.generationLimit 0)) { exact with generations := 1 }
  expectFailure "wire cap includes the advertised Schema and EOS" input
    (.budget .wireLimit) { exact with many.stream.wireBytes := bytes.len - 1 }

  if let some path := directory then
    IO.FS.writeBinFile (path / "mixed-dictionary-value-replacement-writer.arrows") capped.toByteArray
  IO.println "Arrow IPC V5 mixed typed replacement writer: feature, generation, stale index and typed limits passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.Tests
