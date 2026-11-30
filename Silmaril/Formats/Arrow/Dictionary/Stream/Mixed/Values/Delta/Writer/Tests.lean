module

import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Tests

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Tests

open Signed.Writer (RecordColumn)

private def first : List RecordColumn :=
  [.utf8 [some "α", some "", none], .indices [some 0, some 1, none],
   .int32 [some (-1), none, some 1], .indices [some 1, some 0, some 1]]

private def second : List RecordColumn :=
  [.utf8 [none, some "β"], .indices [some 2, some 3],
   .int32 [some (-2), some 7], .indices [some 0, some 1]]

private def third : List RecordColumn :=
  [.utf8 [some "δ", none, some ""], .indices [some 4, none, some 2],
   .int32 [some 9, some 0, some (-1)], .indices [some 3, some 2, some 1]]

private def numericDelta : Step := .append 0 (.int32 [some 2147483647, none, some (-7)])
private def textDelta : Step := .append 1 (.utf8 [some "", some "雪"])

private def input : Input :=
  ⟨[.plain ⟨"label", true, .utf8⟩,
    .dictionary ⟨"amount", true, 0, false⟩ .int32 ⟨.i8, false⟩ (.int32 [some (-2147483648), none]),
    .plain ⟨"count", true, .int32⟩,
    .dictionary ⟨"name", false, 1, false⟩ .utf8 ⟨.i16, true⟩ (.utf8 [some "é", none])],
   [1, 0], [.record first, numericDelta, .record second, textDelta, .record third]⟩

private def utf8 (cells : List (Option String)) : TypedColumn :=
  ⟨.utf8, (Arrow.Writer.ColumnValues.utf8 cells).observe⟩

private def int32 (cells : List (Option Int32)) : TypedColumn :=
  ⟨.int32, (Arrow.Writer.ColumnValues.int32 cells).observe⟩

private def expected (bytes : KBytes) : Trace :=
  ⟨Values.Writer.Tests.input.fields,
   [(1, utf8 [some "é", none]), (0, int32 [some (-2147483648), none])],
   [.record [.plain (utf8 [some "α", some "", none]).cells,
      .dictionary [some 0, some 1, none] (int32 [some (-2147483648), none, none]),
      .plain (int32 [some (-1), none, some 1]).cells,
      .dictionary [some 1, some 0, some 1] (utf8 [none, some "é", none])],
    .append 0 (int32 [some 2147483647, none, some (-7)]),
    .record [.plain (utf8 [none, some "β"]).cells,
      .dictionary [some 2, some 3] (int32 [some 2147483647, none]),
      .plain (int32 [some (-2), some 7]).cells,
      .dictionary [some 0, some 1] (utf8 [some "é", none])],
    .append 1 (utf8 [some "", some "雪"]),
    .record [.plain (utf8 [some "δ", none, some ""]).cells,
      .dictionary [some 4, none, some 2] (int32 [some (-7), none, some 2147483647]),
      .plain (int32 [some 9, some 0, some (-1)]).cells,
      .dictionary [some 3, some 2, some 1] (utf8 [some "雪", some "", none])]],
   .eos (bytes.len - 8)⟩

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (supplied : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits supplied with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"typed dictionary delta writer: {repr cause}")

private def expectFailure (label : String) (supplied : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits supplied with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def observe (wire : KBytes) (limits : Limits) : IO Trace :=
  match Delta.read limits wire with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening written typed dictionary deltas: {repr cause}")

public def run (directory : Option System.FilePath) : IO Unit := do
  let bytes ← write input
  let exact : Limits := { deltas := 2, many := { work := 354, stream := {
    wireBytes := bytes.len, entries := 9, totalRows := 8,
    ipc := { fields := 4, batches := 3, rows := 3, bodyBytes := 88 } } } }
  let capped ← write input exact
  check "exact wire, work, entry, row and frame caps preserve emitted bytes" (capped.beq bytes)
  let trace ← observe capped exact
  check "exact typed bases, updates, index slots, batches and EOS" (trace == expected capped)
  let earlyWire ← write { input with steps := input.steps.take 3 } exact
  check "appending to the second ID leaves earlier observations unchanged"
    ((← observe earlyWire exact) == { trace with events := trace.events.take 3, termination := .eos (earlyWire.len - 8) })
  let reordered ← write { input with baseOrder := [0, 1] } exact
  check "base frame order is independent of schema order and typed record expansions"
    ((← observe reordered exact) == { trace with bases := trace.bases.reverse })
  let empty ← write { input with steps := [.append 0 (.int32 []), .record first] }
  let emptyTrace ← observe empty {}
  check "empty typed append is retained and leaves the base usable"
    (emptyTrace.events == .append 0 (int32 []) :: trace.events.take 1 &&
      emptyTrace.termination == .eos (empty.len - 8))

  expectFailure "the second record cannot refer to a cell appended by the following step"
    { input with steps := [.record first, numericDelta, .record (second.set 3 (.indices [some 2, some 1])),
      textDelta, .record third] } (.baseOrRecord (.shape (.index 4 3 1 (.outOfBounds 0 2 2))))
  expectFailure "wrong typed delta under the correct ID"
    { input with steps := [.record first, .append 0 (.utf8 [some "2147483647"])] } (.deltaType 3 0 .int32 .utf8)
  expectFailure "an appended cell exists at 256 but UInt8 cannot encode its index"
    { input with steps := [.append 0 (.int32 (List.replicate 255 (some 0))),
      .record (second.set 1 (.indices [some 256, some 0]))] }
    (.baseOrRecord (.indexWidth 3 1 0 0 ⟨.i8, false⟩ 256))
  expectFailure "undeclared delta ID" { input with steps := [.append 2 (.int32 [some 3])] } (.unknownId 2 2)
  expectFailure "caller base order must include each supplied ID exactly once"
    { input with baseOrder := [0, 0] } (.budget .baseOrder)
  expectFailure "entry limit is cumulative across typed deltas"
    input (.budget (.encoding .entryLimit)) { exact with many.stream.entries := 8 }
  expectFailure "delta count spans both IDs" input (.deltaLimit 5) { exact with deltas := 1 }
  expectFailure "delta copy and typed rebinding must fit the shared work limit"
    input (.budget .workLimit) { exact with many.work := 290 }
  expectFailure "wire cap includes the last batch and EOS"
    input (.baseOrRecord (.shape (.shape .wireLimit))) { exact with many.stream.wireBytes := bytes.len - 1 }
  if let some path := directory then
    IO.FS.writeBinFile (path / "mixed-dictionary-value-delta-writer.arrows") capped.toByteArray
  IO.println "Arrow IPC V5 mixed dictionary value delta writer: per-frame indices, typed readback and limits passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Tests
