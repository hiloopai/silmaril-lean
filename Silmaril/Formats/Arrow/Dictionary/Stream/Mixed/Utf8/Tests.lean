module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Tests

private def check (label : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError label)

private def packed (bytes : ByteArray) : KBytes :=
  .leaf bytes.size (KBytes.leVal bytes.data.toList)

private def source : KBytes :=
  packed (include_bytes "../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-utf8-int32.arrows")

private def deltas : KBytes :=
  packed (include_bytes "../../../../../../../tests/formats/arrow-ipc/dictionary/many-dictionary-deltas.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def plainUtf8 (values : List (Option String)) : ObservedColumn :=
  .plain (values.map (Option.map Value.utf8))

private def plainInt32 (values : List (Option Int32)) : ObservedColumn :=
  .plain (values.map (Option.map Value.int32))

private def expected : Trace :=
  ⟨[.plain ⟨"label", true, .utf8⟩, .dictionary ⟨"fruit", true, 0, true⟩,
    .plain ⟨"count", true, .int32⟩, .plain ⟨"note", false, .utf8⟩,
    .dictionary ⟨"port", false, 1, false⟩, .plain ⟨"required", false, .int32⟩],
   [(0, [some "été", none, some "🍐"]), (1, [some "雪", some "Paris"])],
   [[plainUtf8 [some "", none, some "α", some "🍐"],
     .dictionary ⟨[some 2, none, some 1, some 0], [some "🍐", none, none, some "été"]⟩,
     plainInt32 [some (-1), none, some 17, some (-2147483648)],
     plainUtf8 [some "雪", some "", some "東京", some "é"],
     .dictionary ⟨[some 1, some 0, some 1, some 0], [some "Paris", some "雪", some "Paris", some "雪"]⟩,
     plainInt32 [some 0, some (-8), some 12, some 2147483647]],
    [.plain [], .dictionary ⟨[], []⟩, .plain [], .plain [], .dictionary ⟨[], []⟩, .plain []],
    [plainUtf8 [none, some "été"],
     .dictionary ⟨[some 0, some 2], [some "été", some "🍐"]⟩,
     plainInt32 [some 7, some (-10)], plainUtf8 [some "", some "β"],
     .dictionary ⟨[some 1, some 0], [some "Paris", some "雪"]⟩, plainInt32 [some 9, some 0]]],
   .eos 2424⟩

private def observe (input : KBytes) (limits : Limits := {}) : IO Trace :=
  match Utf8.read limits input with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening mixed Utf8 dictionary stream: {repr cause}")

private def expectStop (label : String) (input : KBytes) (stop : Termination) (complete : Nat)
    (limits : Limits := {}) (bases : Many.Bases := expected.bases) : IO Unit := do
  let trace ← observe input limits
  check s!"{label}: expected {repr stop}, got {repr trace.termination}" (trace.termination == stop)
  check (label ++ " original bases") (trace.bases == bases)
  check (label ++ " original batch prefix") (trace.batches == expected.batches.take complete)

public def run : IO Unit := do
  let exact : Limits := { work := 329, stream := {
    entries := 5, wireBytes := 2432, totalRows := 6, ipc := { fields := 6, batches := 3, rows := 4 } } }
  check "PyArrow producer preserves each field and typed batch at exact shared limits"
    ((← observe source exact) == expected)
  let schema := source.slice 0 496
  let fruit := source.slice 496 216
  let port := source.slice 712 208
  let records := source.slice 920 1512
  let permuted := schema ++ port ++ fruit ++ records
  check "reversing complete base frames preserves every schema ID expansion"
    ((← observe (packed permuted.toByteArray) exact) == { expected with bases := expected.bases.reverse })
  expectStop "a record before the second base"
    (schema ++ fruit ++ records) (.failed 1 712 (.stream (.missingBases 1))) 0 {} (expected.bases.take 1)
  expectStop "full frame after the bases" (source.slice 0 920 ++ port ++ records)
    (.failed 2 920 (.stream (.duplicateBase 1))) 0
  expectStop "delta after the bases" (source.slice 0 920 ++ deltas.slice 1264 216 ++ records)
    (.failed 2 920 (.stream (.frame .delta))) 0

  -- The last record body starts at 2336. The note field's offset table is
  -- descriptor 8, at body offset 48. Give its first row an out-of-range end.
  let invalidOffset := patch source 2388 4 3
  let invalidNote := Termination.failed 4 1920 (.column 3 (.malformed .stringOffsets))
  expectStop "bad offset in the second plain Utf8 field" invalidOffset invalidNote 2
  expectStop "bad offset in a null Utf8 slot"
    (patch source 2348 4 6) (.failed 4 1920 (.column 0 (.malformed .stringOffsets))) 2
  expectStop "bad Utf8 note wins over a later invalid dictionary index"
    (patch invalidOffset 2408 4 2) invalidNote 2
  expectStop "earlier dictionary field wins over the invalid note"
    (patch invalidOffset 2368 4 3) (.failed 4 1920 (.index 1 0 (.indexOutOfBounds 0 3 3))) 2
  expectStop "late dictionary uses its own smaller base"
    (patch source 2408 4 2) (.failed 4 1920 (.index 4 1 (.indexOutOfBounds 0 2 2))) 2
  expectStop "invalid Utf8 bytes use the string field position"
    (patch source 2400 1 255) (.failed 4 1920 (.column 3 (.malformed .invalidUtf8))) 2

  let layout := Error.stream (.frame (.body (.malformed .batchLayout)))
  expectStop "missing descriptor in mixed-arity vector" (patch source 2004 4 13)
    (.failed 4 1920 layout) 2
  expectStop "plain Utf8 node row count must equal batch row count" (patch source 2288 8 1)
    (.failed 4 1920 layout) 2
  expectStop "a required plain Utf8 field cannot declare a null" (patch source 2296 8 1)
    (.failed 4 1920 layout) 2
  expectStop "trailing byte after EOS" (source ++ .leaf 1 0)
    (.failed 5 2424 (.stream (.frame .trailingBytes))) 3
  expectStop "shared entry budget" source
    (.failed 1 712 (.stream (.frame .entryLimit))) 0 { exact with stream.entries := 4 } (expected.bases.take 1)
  expectStop "shared row budget" source
    (.failed 4 1920 (.stream (.frame .rowLimit))) 2 { exact with stream.totalRows := 5 }
  expectStop "shared work includes all six columns and the EOS probe" source
    (.failed 5 2424 (.stream .workLimit)) 3 { exact with work := 328 }
  check "old mixed reader keeps its Int32-only plain field contract"
    (match Mixed.read {} source with
     | .error (.frame (.schema (.unsupported (.fieldType 5)))) => true
     | _ => false)
  IO.println "Arrow IPC V5 mixed Utf8, Int32 and dictionary stream: per-field spans, typed values and localized refusals passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Tests
