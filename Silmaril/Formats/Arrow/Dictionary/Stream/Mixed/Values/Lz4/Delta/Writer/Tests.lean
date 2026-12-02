module

import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer.Tests

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Writer.Tests

open Values.Delta.Writer (Input)
open Values.Lz4.Delta (Limits Trace)
open Values.Lz4.Writer (Policy)

private def input : Input := Values.Zstd.Delta.Writer.Tests.input

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (source : Input) (limits : Limits := {}) (policy : Policy := .uniformRuns) : IO KBytes :=
  match emit limits policy source with
  | .ok wire => pure wire
  | .error cause => throw (IO.userError s!"typed LZ4 delta writer: {repr cause}")

private def observe (wire : KBytes) (limits : Limits := {}) : IO Trace :=
  match Lz4.Delta.read limits wire with
  | .ok seen => pure seen
  | .error cause => throw (IO.userError s!"opening written typed LZ4 deltas: {repr cause}")

private def expectFailure (label : String) (source : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits .uniformRuns source with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

public def run (directory : Option System.FilePath) : IO Unit := do
  let wire ← write input
  let tight : Limits := {
    deltas := 2
    lz4 := {
      typed.work := 5819
      typed.stream := {
        entries := 43
        totalRows := 96
        wireBytes := wire.len
        ipc := { fields := 4, batches := 3, rows := 32, bodyBytes := 408 } }
      physicalBytes := 1336
      body := { buffers := 9, bodyBytes := 408, bufferBytes := 158, compressedBytes := 52, expandedBytes := 1575 } } }
  let exact ← write input tight
  check "exact cumulative limits preserve emitted bytes" (exact.beq wire)
  let trace ← observe exact tight
  let .ok (_, true, fields) := Stream.Internal.openWith readMixedValueLz4Schema tight.lz4.typed.stream exact
    | throw (IO.userError "COMPRESSED_BODY must be advertised")
  check "original schema field order, index widths and types" (fields == input.fields)
  let .ok raw := Values.Delta.Writer.emit {} input | throw (IO.userError "write uncompressed reference")
  let .ok reference := Values.Delta.read {} raw | throw (IO.userError "read uncompressed reference")
  check "ordered typed bases, appends and records match the uncompressed reference through EOS"
    (trace.fields == input.fields && trace.fields == reference.fields &&
      trace.bases.map Prod.fst == [1, 0] && trace.bases == reference.bases &&
      trace.events == reference.events && trace.termination == .eos (wire.len - 8))
  let earlier ← observe (← write { input with steps := input.steps.take 3 })
  check "later appends preserve earlier record observations"
    (earlier.bases == trace.bases && earlier.events == trace.events.take 3)
  let literal ← write input {} .literal
  check "literal-only frames produce the same typed events"
    (wire.len < literal.len && (← observe literal) == { trace with termination := .eos (literal.len - 8) })
  let [.record [_, .dictionary nullable ints, _, .dictionary required names], _, _, _, _] := trace.events
    | throw (IO.userError "typed dictionary slots in first record")
  check "original nullable slots and required live null references remain distinct"
    (nullable.take 3 == [some 0, some 1, none] && ints.cells.take 3 ==
      [some (.int32 (-2147483648)), none, none] &&
      required[0]? == some (some 1) && names.cells[0]? == some none)

  let [.record first, numeric, .record middle, _, _] := input.steps
    | throw (IO.userError "expected a numeric append between the first two records")
  expectFailure "future index" { input with steps := [.record middle, numeric] }
    (.planning (.baseOrRecord (.shape (.index 2 1 0 (.outOfBounds 0 4 4)))))
  expectFailure "wrong typed delta" { input with steps := [.record first, .append 0 (.utf8 [some "wrong"])] }
    (.planning (.deltaType 3 0 .int32 .utf8))
  expectFailure "unknown delta ID" { input with steps := [.append 7 (.int32 [])] }
    (.planning (.unknownId 2 7))

  let tooWide := first.set 1 (.indices (List.replicate 32 (some 256)))
  expectFailure "wire width is checked even when an append makes the index in bounds"
    { input with steps := [.append 0 (.int32 (List.replicate 253 (some 0))), .record tooWide] }
    (.planning (.baseOrRecord (.indexWidth 3 1 0 0 ⟨.i8, false⟩ 256)))

  expectFailure "cumulative append limit" input (.planning (.deltaLimit 5)) { tight with deltas := 1 }
  expectFailure "cumulative dictionary entries" input (.planning (.budget (.encoding .entryLimit)))
    { tight with lz4.typed.stream.entries := 42 }
  expectFailure "cumulative physical bytes" input (.encoding (.limit 6 .physicalBytes 256 255))
    { tight with lz4.physicalBytes := 1335 }
  expectFailure "cumulative expanded bytes" input (.encoding (.limit 6 .expandedBytes 372 371))
    { tight with lz4.body.expandedBytes := 1574 }
  expectFailure "cumulative wire bytes" input (.encoding (.limit 6 .wireBytes 584 583))
    { tight with lz4.typed.stream.wireBytes := wire.len - 1 }
  expectFailure "cumulative traversal, append copy and expansion work" input (.encoding (.limit 6 .work 957 956))
    { tight with lz4.typed.work := 5818 }
  expectFailure "per-body LZ4 payload cap" input (.encoding (.buffer 6 (.limit 6 .compressedBytes 52 51)))
    { tight with lz4.body.compressedBytes := 51 }
  expectFailure "per-buffer input and output cap" input (.encoding (.buffer 6 (.limit 1 .bufferBytes 158 157)))
    { tight with lz4.body.bufferBytes := 157 }

  if let some path := directory then
    IO.FS.createDirAll path
    IO.FS.writeBinFile (path / "typed-lz4-delta-stream-writer.arrows") exact.toByteArray
    IO.FS.writeBinFile (path / "typed-lz4-delta-stream-writer-plain.arrows") raw.toByteArray
  IO.println "Arrow IPC typed LZ4 delta stream writer: ordered appends, frame-local slots, null routes and exact limits passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Writer.Tests
