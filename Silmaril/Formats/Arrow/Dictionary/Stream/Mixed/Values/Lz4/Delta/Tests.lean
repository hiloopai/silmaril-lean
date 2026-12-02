module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Tests

open Values.Delta (Event replay)

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def pack (bytes : ByteArray) : KBytes := BodyCompression.Internal.pack bytes.data.toList

private def wire : KBytes :=
  pack (include_bytes
    "../../../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-value-deltas-lz4.arrows")

private def plain : KBytes :=
  pack (include_bytes
    "../../../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-value-deltas-lz4-reference.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  pack <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def observe (source : KBytes) (limits : Limits := {}) : IO Trace :=
  match read limits source with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening typed LZ4 delta stream: {repr cause}")

private def expectStop (label : String) (source : KBytes) (stop : Termination) (expected : Trace)
    (events : Nat) (limits : Limits := {}) : IO Unit := do
  let trace ← observe source limits
  check s!"{label}: expected {repr stop}, got {repr trace.termination}" (trace.termination == stop)
  check (label ++ " preserves the completed typed prefix")
    (trace.fields == expected.fields && trace.bases == expected.bases &&
      trace.events == expected.events.take events)

private def tight : Limits := {
  deltas := 2
  lz4 := {
    typed.work := 15624
    typed.stream := {
      wireBytes := 4664
      entries := 100
      totalRows := 384
      ipc := { fields := 4, rows := 128, batches := 4, bodyBytes := 592 } }
    physicalBytes := 2240
    body := {
      bodyBytes := 592
      buffers := 9
      expandedBytes := 8120
      compressedBytes := 492
      bufferBytes := 869 } } }

public def run : IO Unit := do
  let trace ← observe wire tight
  let .ok reference := Values.Delta.read {} plain | throw (IO.userError "open the uncompressed typed reference")
  check "exact typed bases and frame-local events through EOS"
    (trace.fields == reference.fields && trace.bases == reference.bases && trace.events == reference.events &&
      trace.events.length == 6 && trace.termination == .eos 4656)
  let [.record [_, .dictionary indices ints, _, .dictionary required strings],
      .append 0 numeric, .record _, .append 1 text, .record _, .record empty] := trace.events
    | throw (IO.userError "typed appends, records and empty batch")
  check "typed appends, nullable slots and required live references to null cells"
    (numeric.kind == .int32 && numeric.cells.length == 64 && text.kind == .utf8 && text.cells.length == 32 &&
      indices.take 3 == [some 0, some 1, none] && ints.cells.take 3 ==
        [some (.int32 (-2147483648)), none, none] &&
      required[0]? == some (some 1) && strings.cells[0]? == some none &&
      empty == [.plain [], .dictionary [] ⟨.int32, []⟩, .plain [], .dictionary [] ⟨.utf8, []⟩])
  let middle := replay trace.bases (trace.events.take 2)
  let final := replay trace.bases trace.events
  check "appending to one ID leaves the other ID unchanged"
    (middle.lookup 1 == trace.bases.lookup 1 && final.lookup 0 == middle.lookup 0 &&
      (final.lookup 1).any (fun base => base.cells.length == 34))

  -- Rewrite only the numeric append's bitmap as an Arrow literal.
  let bitmap := (plain.readLE 3544 8).getD 0
  let literal := patch (patch (patch (patch wire 1960 8 16) 2008 8 (2^64 - 1)) 2016 8 bitmap) 2024 15 0
  check "the literal delta preserves the same EOS trace" ((← observe literal tight) == trace)
  -- Move an intact record with a new index before its numeric append.
  let earlyRecord := wire.slice 0 1824 ++ wire.slice 2096 912 ++ wire.slice 1824 272 ++
    wire.slice 3008 (wire.len - 3008)
  expectStop "future index" earlyRecord (.failed 3 1824 (.codec (.typed (.index 1 0 (.outOfBounds 0 2 2))))) trace 1

  expectStop "a full replacement is refused" (patch wire 3075 1 0)
    (.failed 5 3008 (.lifecycle (.replacement 1))) trace 3
  expectStop "an unknown delta ID is refused" (patch wire 3080 8 99)
    (.failed 5 3008 (.lifecycle (.stream (.unknownId 99)))) trace 3
  expectStop "UTF-8 delta layout cannot update the Int32 ID" (patch wire 3080 8 0)
    (.failed 5 3008 (.codec (.typed (.stream (.frame (.body (.malformed .batchLayout))))))) trace 3
  expectStop "a malformed compressed update buffer is localized" (patch wire 3256 4 0)
    (.failed 5 3008 (.codec (.buffer (.descriptor 1 (.frame .magic))))) trace 3
  expectStop "a linked block frame is outside the profile" (patch wire 3260 1 0x40)
    (.failed 5 3008 (.codec (.buffer (.descriptor 1 (.frame .flags))))) trace 3
  let early := wire.slice 0 384 ++ wire.slice 1824 272 ++ wire.slice 616 (wire.len - 616)
  let earlyTrace ← observe early
  check "append before the initial full base is refused"
    (earlyTrace.bases.isEmpty && earlyTrace.events.isEmpty &&
      earlyTrace.termination == .failed 0 384 (.codec (.typed (.stream (.frame .delta)))))

  check "cumulative wire bytes are checked before the opening schema"
    (match read { tight with lz4.typed.stream.wireBytes := 4663 } wire with
      | .error (.frame .wireLimit) => true
      | _ => false)
  expectStop "cumulative physical bytes" wire (.failed 7 4320 (.codec (.physicalLimit 32 31))) trace 5
    { tight with lz4.physicalBytes := 2239 }
  expectStop "cumulative expanded bytes" wire (.failed 7 4320 (.codec (.buffer (.expansionLimit 4 3)))) trace 5
    { tight with lz4.body.expandedBytes := 8119 }
  expectStop "per-body codec bytes" wire (.failed 4 2096 (.codec (.buffer (.compressedBytesLimit 492 491)))) trace 2
    { tight with lz4.body.compressedBytes := 491 }
  expectStop "cumulative entry capacity" wire (.failed 5 3008 (.lifecycle (.values 1 (.stream .entryLimit)))) trace 3
    { tight with lz4.typed.stream.entries := 99 }
  expectStop "append fuel" wire (.failed 5 3008 (.lifecycle .deltaLimit)) trace 3 { tight with deltas := 1 }
  expectStop "copy and rebind work precede expansion" wire
    (.failed 3 1824 (.lifecycle (.values 0 .dictionaryWorkLimit))) trace 1
    { tight with lz4.typed.work := 4940 }
  expectStop "cumulative work reaches EOS only at the exact cap" wire
    (.failed 8 4656 (.lifecycle (.stream .workLimit))) trace 6
    { tight with lz4.typed.work := 15623 }

  IO.println "Arrow IPC typed LZ4 deltas: genuine appends, frame-local optional slots, exact budgets and first refusals passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Tests
