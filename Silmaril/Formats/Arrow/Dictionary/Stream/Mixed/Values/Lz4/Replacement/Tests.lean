module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Replacement.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Tests

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Replacement.Tests

open Values.Replacement (Event initial replay)

private def pack (bytes : ByteArray) : KBytes := BodyCompression.Internal.pack bytes.data.toList

private def producer : KBytes := pack (include_bytes
  "../../../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-value-replacements-lz4.arrows")

private def advertised : KBytes := pack (include_bytes
  "../../../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-value-replacements-lz4-advertised.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  pack <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def observe (input : KBytes) (limits : Limits := {}) : IO Trace :=
  match Lz4.Replacement.read limits input with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening typed LZ4 replacement stream: {repr cause}")

private def expectStop (label : String) (input : KBytes) (stop : Termination) (expected : Trace)
    (events : Nat) (limits : Limits := {}) : IO Unit := do
  let trace ← observe input limits
  check s!"{label}: expected {repr stop}, got {repr trace.termination}" (trace.termination == stop)
  check (label ++ " preserves the completed typed prefix")
    (trace.fields == expected.fields && trace.bases == expected.bases &&
      trace.events == expected.events.take events)

private def tight : Limits := {
  updates := 4, decodedEntries := 169, generations := 2
  lz4 := {
    typed.work := 32306
    typed.stream := {
      wireBytes := 6648, entries := 111, totalRows := 640
      ipc := { fields := 4, rows := 128, batches := 5, bodyBytes := 616, metadataBytes := 424 } }
    physicalBytes := 3520
    body := { bodyBytes := 616, buffers := 9, bufferBytes := 2477, compressedBytes := 506, expandedBytes := 20573 } } }

public def run : IO Unit := do
  let trace ← observe advertised tight
  check s!"exact LZ4 and lifecycle limits: {repr trace.termination}"
    (trace.advertised && trace.compressedBody && trace.fields == Values.Tests.expected.fields &&
      trace.termination == .eos 6640)
  let [Event.record firstGen [_, .dictionary slots amounts, _, .dictionary required names],
      .dictionary 0 .replace numbers, .record numberGen _, .dictionary 1 .replace strings,
      .record nameGen _, .dictionary 0 .append tail, .record appendGen [_, .dictionary appended added, _, _],
      .dictionary 0 .replace empty, .record emptyGen [_, .dictionary emptySlots emptyValues, _, _]] := trace.events
    | throw (IO.userError "expected ordered Int32 and UTF-8 replacements, append and empty generation")
  check "each full replacement advances only the named generation and the append preserves it"
    ([firstGen, numberGen, nameGen, appendGen, emptyGen] ==
      [[(0, 0), (1, 0)], [(0, 1), (1, 0)], [(0, 1), (1, 1)], [(0, 1), (1, 1)], [(0, 2), (1, 1)]])
  check "original null indices and live null selections remain distinct"
    (slots.take 4 == [some 97, some 1, none, some 0] &&
      amounts.cells.take 4 == [some (.int32 17), none, none, some (.int32 (-2147483648))] &&
      required[0]? == some (some 1) && names.cells[0]? == some none)
  let snapshot := initial trace.fields trace.bases
  let afterInt := replay snapshot (trace.events.take 2)
  let final := replay snapshot trace.events
  check "the shrinks preserve other IDs, the append exposes a new slot, and null slots survive an empty dictionary"
    (numbers.cells.length == 50 && strings.cells.length == 7 && tail.cells == [some (.int32 (-7))] &&
      afterInt.bases.lookup 1 == snapshot.bases.lookup 1 && final.bases.lookup 1 == some strings &&
      final.bases.lookup 0 == some empty && empty.cells.isEmpty &&
      appended[0]? == some (some 50) && added.cells[0]? == some (some (.int32 (-7))) &&
      emptySlots == List.replicate 128 none && emptyValues.cells == List.replicate 128 none)

  let unadvertised ← observe producer
  check "original PyArrow producer retains its first batch and refuses the unadvertised full update"
    (!unadvertised.advertised && !unadvertised.compressedBody && unadvertised.events == trace.events.take 1 &&
      unadvertised.termination == .failed 3 1936 (.lifecycle (.replacementFeature 0)))
  expectStop "an exact EOS before later updates preserves the first batch" (advertised.slice 0 1984 ++ .leaf 8 0xffffffff)
    (.eos 1984) trace 1
  check "the strict and append-only LZ4 entry points preserve their schema policy"
    (match Lz4.read {} advertised, Lz4.Delta.read {} advertised with
     | .error (.frame (.schema (.unsupported .schemaFeatures))),
       .error (.frame (.schema (.unsupported .schemaFeatures))) => true
     | _, _ => false)

  -- These copies omit a complete base, relabel the UTF-8 replacement as
  -- Int32, and replay the prior record after the UTF-8 shrink.
  let missing := advertised.slice 0 704 ++ advertised.slice 1064 (advertised.len - 1064)
  expectStop "record before all full bases" missing (.failed 1 704 (.lifecycle (.stream (.missingBases 1))))
    { trace with bases := trace.bases.take 1 } 0
  expectStop "UTF-8 replacement cannot update an Int32 ID" (patch advertised 3240 8 0)
    (.failed 5 3176 (.codec (.typed (.stream (.frame (.body (.malformed .batchLayout))))))) trace 3
  let retired := advertised.slice 0 3504 ++ advertised.slice 2248 928 ++ advertised.slice 4416 (advertised.len - 4416)
  expectStop "retired required-field slot after UTF-8 shrink" retired
    (.failed 6 3504 (.codec (.typed (.index 3 1 (.outOfBounds 0 12 7))))) trace 4

  expectStop "retired values do not refund cumulative decode credits" advertised
    (.failed 7 4416 (.lifecycle (.values 0 .decodedEntriesLimit))) trace 5 { tight with decodedEntries := 168 }
  expectStop "cumulative expanded bytes one short" advertised
    (.failed 10 5704 (.codec (.buffer (.expansionLimit 3828 3827)))) trace 8 { tight with lz4.body.expandedBytes := 20572 }
  expectStop "cumulative work includes inspection of the original EOS" advertised
    (.failed 11 6640 (.lifecycle (.stream .workLimit))) trace 9 { tight with lz4.typed.work := 32305 }
  IO.println "Arrow IPC typed LZ4 replacements: genuine typed updates, active slots, prefix and exact limits passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Replacement.Tests
