module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Tests

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Tests

open Values (TypedColumn)
open Values.Replacement (Event initial replay)

private def pack (bytes : ByteArray) : KBytes := BodyCompression.Internal.pack bytes.data.toList

private def producer : KBytes := pack (include_bytes
  "../../../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-value-replacements-zstd.arrows")

private def advertised : KBytes := pack (include_bytes
  "../../../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-value-replacements-zstd-advertised.arrows")

private def uncompressed : KBytes := pack (include_bytes
  "../../../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-value-replacements-zstd-reference.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  pack <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def observe (source : KBytes) (limits : Limits := {}) : IO Trace :=
  match Zstd.Replacement.read limits source with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening typed ZSTD replacement stream: {repr cause}")

private def expectStop (label : String) (source : KBytes) (stop : Termination) (expected : Trace)
    (events : Nat) (limits : Limits := {}) : IO Unit := do
  let trace ← observe source limits
  check s!"{label}: expected {repr stop}, got {repr trace.termination}" (trace.termination == stop)
  check (label ++ " preserves the completed typed prefix")
    (trace.fields == expected.fields && trace.bases == expected.bases &&
      trace.events == expected.events.take events)

private def tight : Limits := {
  updates := 4
  decodedEntries := 169
  generations := 2
  zstd := {
    typed.work := 31522
    typed.stream := {
      wireBytes := 5864, entries := 111, totalRows := 640
      ipc := { fields := 4, rows := 128, batches := 5, bodyBytes := 480, metadataBytes := 424 } }
    physicalBytes := 2648
    body := {
      observation := { totalRows := 809, totalCells := 2729 }
      schemaNameBytes := 20, expandedBytes := 20573, compressedBytes := 1968, blocks := 51,
      historyWork := 0, entropyWork := 3041975 } } }

public def run : IO Unit := do
  let trace ← observe advertised tight
  check s!"exact limits retain both features and EOS: {repr trace.termination}, {repr trace.fields}"
    (trace.advertised && trace.compressedBody && trace.fields == Values.Tests.expected.fields &&
      trace.termination == .eos 5856)
  -- The two producers have identical schemas. Give the plain producer
  -- only DICTIONARY_REPLACEMENT and leave every following frame intact.
  let plain := patch (advertised.slice 0 432) 60 4 1 ++ uncompressed.slice 384 (uncompressed.len - 384)
  let .ok reference := Values.Replacement.read {} plain
    | throw (IO.userError "open uncompressed typed replacement reference")
  check s!"compressed snapshots match every uncompressed event: {repr reference.termination}"
    (reference.advertised && trace.fields == reference.fields && trace.bases == reference.bases &&
      trace.events == reference.events && reference.termination == .eos (plain.len - 8))
  let generations0 := [(0, 0), (1, 0)]
  let generations1 := [(0, 1), (1, 0)]
  let generations2 := [(0, 1), (1, 1)]
  let generations3 := [(0, 2), (1, 1)]
  let [Event.record firstTags first, .dictionary 0 .replace ints, .record intTags _,
      .dictionary 1 .replace names, .record nameTags afterName, .dictionary 0 .append tail,
      .record appendTags afterAppend, .dictionary 0 .replace empty, .record emptyTags afterEmpty] := trace.events
    | throw (IO.userError s!"expected replacements, append and empty generation, got {repr trace.termination}")
  check "per-ID generations advance on full updates, including an empty generation"
    ([firstTags, intTags, nameTags, appendTags, emptyTags] ==
      [generations0, generations1, generations2, generations2, generations3])
  check "typed replacement layouts, shrinking bases and append values"
    (trace.bases.map (fun (id, column) => (id, column.kind, column.cells.length)) ==
      [(0, .int32, 98), (1, .utf8, 13)] &&
      ints.kind == .int32 && ints.cells.length == 50 && ints.cells.take 2 == [some (.int32 2147483647), none] &&
      names.kind == .utf8 && names.cells.length == 7 && names.cells[1]? == some none &&
      tail == (⟨.int32, [some (.int32 (-7))]⟩ : TypedColumn) && empty.cells.isEmpty)
  let [_, .dictionary slots amounts, _, .dictionary required text] := first
    | throw (IO.userError "typed first record")
  check "nullable slots distinguish null indices from live null selections in both dictionary types"
    (slots.take 4 == [some 97, some 1, none, some 0] &&
      amounts.cells.take 4 == [some (.int32 17), none, none, some (.int32 (-2147483648))] &&
      required[0]? == some (some 1) && text.cells[0]? == some none)
  let [_, .dictionary _ activeInts, _, .dictionary activeNameSlots activeNames] := afterName
    | throw (IO.userError "typed record after UTF-8 replacement")
  check "UTF-8 shrink keeps the active Int32 replacement and separates live null and empty text"
    (activeInts.cells.take 3 == [none, some (.int32 2147483647), none] &&
      activeNameSlots.take 4 == [some 0, some 1, some 6, some 1] &&
      activeNames.cells[1]? == some none)
  let [_, .dictionary appendSlots appendValues, _, _] := afterAppend
    | throw (IO.userError "typed record after append")
  let [_, .dictionary emptySlots emptyValues, _, _] := afterEmpty
    | throw (IO.userError "typed record after empty replacement")
  check "append adds a live slot, and an empty replacement still accepts null slots"
    (appendSlots[0]? == some (some 50) && appendValues.cells[0]? == some (some (.int32 (-7))) &&
      emptySlots == List.replicate 128 none && emptyValues.cells == List.replicate 128 none)
  let snapshot := initial trace.fields trace.bases
  let afterInt := replay snapshot (trace.events.take 2)
  let final := replay snapshot trace.events
  check "the Int32 replacement leaves the UTF-8 base unchanged, and the final Int32 shrink leaves UTF-8 intact"
    (afterInt.bases.lookup 1 == snapshot.bases.lookup 1 && final.bases.lookup 1 == some names &&
      final.bases.lookup 0 == some empty)
  let firstOnly := advertised.slice 0 1808 ++ .leaf 8 0xffffffff
  expectStop "the first record is unchanged when later generations are absent" firstOnly (.eos 1808) trace 1

  let unadvertised ← observe producer
  check "PyArrow's unedited stream opens without features and refuses the first full update"
    (!unadvertised.advertised && !unadvertised.compressedBody && unadvertised.events == trace.events.take 1 &&
      unadvertised.termination == .failed 3 1760 (.lifecycle (.replacementFeature 0)))
  let replacedFeature := patch advertised 64 8 2
  check "duplicate Schema features are refused"
    (match Zstd.Replacement.read {} replacedFeature with
     | .error (.frame (.schema (.unsupported .schemaFeatures))) => true
     | _ => false)
  let swapped := patch (patch advertised 64 8 2) 72 8 1
  check "the two Schema features are independent of vector order" ((← observe swapped tight) == trace)
  check "existing ZSTD strict and append-only readers reject the new feature vector"
    (match Zstd.read {} advertised, Zstd.Delta.read {} advertised with
     | .error (.frame (.schema (.unsupported .schemaFeatures))),
       .error (.frame (.schema (.unsupported .schemaFeatures))) => true
     | _, _ => false)

  -- Omit the complete UTF-8 base before the first record.
  let missing := advertised.slice 0 696 ++ advertised.slice 1048 (advertised.len - 1048)
  let refused ← observe missing
  check "record before all full bases"
    (refused.bases == trace.bases.take 1 && refused.events.isEmpty &&
      refused.termination == .failed 1 696 (.lifecycle (.stream (.missingBases 1))))
  -- Relabel only the original UTF-8 replacement's dictionary ID.
  expectStop "UTF-8 replacement layout cannot update the Int32 ID" (patch advertised 2888 8 0)
    (.failed 5 2824 (.codec (.typed (.stream (.frame (.body (.malformed .batchLayout))))))) trace 3
  -- Reuse the previous complete record frame. Its slot 12 is now retired.
  let stale := advertised.slice 0 3144 ++ advertised.slice 2064 760 ++ advertised.slice 3904 (advertised.len - 3904)
  expectStop "stale required-field index after the UTF-8 shrink" stale
    (.failed 6 3144 (.codec (.typed (.index 3 1 (.outOfBounds 0 12 7))))) trace 4

  expectStop "initial active entry capacity" advertised
    (.failed 1 696 (.lifecycle (.stream (.frame .entryLimit)))) { trace with bases := trace.bases.take 1 } 0
    { tight with zstd.typed.stream.entries := 110 }
  expectStop "retired slots do not refund decoded entries" advertised
    (.failed 7 3904 (.lifecycle (.values 0 .decodedEntriesLimit))) trace 5
    { tight with decodedEntries := 168 }
  expectStop "highest generation applies per ID" advertised
    (.failed 9 4888 (.lifecycle (.generationLimit 0))) trace 7 { tight with generations := 1 }
  expectStop "update count includes appends and full replacements" advertised
    (.failed 9 4888 (.lifecycle .updateLimit)) trace 7 { tight with updates := 3 }
  expectStop "copy and rebind work checked before decoding replacement" advertised
    (.failed 3 1808 (.lifecycle (.values 0 .dictionaryWorkLimit))) trace 1
    { tight with zstd.typed.work := 8108 }
  expectStop "cumulative physical bytes" advertised (.failed 10 5048 (.codec (.physicalLimit 480 479))) trace 8
    { tight with zstd.physicalBytes := 2647 }
  expectStop "cumulative expanded bytes" advertised
    (.failed 10 5048 (.codec (.buffer (.expansionLimit 3828 3827)))) trace 8
    { tight with zstd.body.expandedBytes := 20572 }
  expectStop "cumulative compressed payload bytes" advertised
    (.failed 10 5048 (.codec (.buffer (.compressedBytesLimit 365 364)))) trace 8
    { tight with zstd.body.compressedBytes := 1967 }
  expectStop "cumulative ZSTD blocks" advertised (.failed 10 5048 (.codec (.buffer (.blockLimit 8 7)))) trace 8
    { tight with zstd.body.blocks := 50 }
  expectStop "cumulative ZSTD entropy allowance" advertised
    (.failed 10 5048 (.codec (.buffer (.entropyWorkLimit 529389 529388)))) trace 8
    { tight with zstd.body.entropyWork := 3041974 }
  expectStop "cumulative work includes EOS inspection" advertised
    (.failed 11 5856 (.lifecycle (.stream .workLimit))) trace 9 { tight with zstd.typed.work := 31521 }
  check "wire cap includes all generations and EOS"
    (match Zstd.Replacement.read { tight with zstd.typed.stream.wireBytes := 5863 } advertised with
     | .error (.frame .wireLimit) => true
     | _ => false)
  IO.println "Arrow IPC typed ZSTD replacements: genuine typed updates, active slots, prefix and exact limits passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Tests
