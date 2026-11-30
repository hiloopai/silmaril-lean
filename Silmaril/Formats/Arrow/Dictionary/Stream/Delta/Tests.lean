module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Tests

open Silmaril Silmaril.Formats.Arrow

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def packed (bytes : ByteArray) : KBytes :=
  .leaf bytes.size (KBytes.leVal bytes.data.toList)

private def wire : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/midstream-deltas.arrows")

private def simpleDelta : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/delta.arrows")

private def replacement : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/replacement.arrows")

private def schemaOnly : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/schema-only.arrows")

private def emptyBase : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/empty-dictionary.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun bytes (byte, index) => bytes.set! (offset + index) byte) input.toByteArray

private def observe (input : KBytes) (limits : Limits := {}) : IO Trace :=
  match read limits input with
  | .ok trace => pure trace
  | .error err => throw (IO.userError s!"opening delta stream: {repr err}")

private def expected : Trace :=
  ⟨⟨"label", true, 0, true⟩, some [some "été", some ""],
    [.record ⟨[some 1, none, some 0], [some "", none, some "été"]⟩,
      .append [none, some "🧪"],
      .record ⟨[some 3, some 0, some 2, none], [some "🧪", some "été", none, none]⟩,
      .record ⟨[], []⟩, .append [some "雪"],
      .record ⟨[some 4, some 2, some 1, some 3, some 0],
        [some "雪", none, some "", some "🧪", some "été"]⟩,
      .record ⟨[some 2, some 4, none], [none, some "雪", none]⟩], .eos 1576⟩

private def expectStop (label : String) (input : KBytes) (termination : Termination)
    (completed : Nat) (limits : Limits := {}) : IO Unit := do
  let trace ← observe input limits
  check s!"{label}: expected {repr termination}, got {repr trace.termination}"
    (trace.termination == termination)
  check (label ++ " completed prefix") (trace.events == expected.events.take completed)
  check (label ++ " base") (trace.base == expected.base)

/-- Insert an alternate DictionaryBatch table before the old payload. Only
the DictionaryBatch ID changes. The nested RecordBatch stays intact. -/
private def wrongDeltaId : KBytes :=
  let preceding := patch (patch (wire.slice 0 586) 540 4 208) 572 4 28
  let differentId := KBytes.leVal
    [10, 0, 17, 0, 8, 0, 4, 0, 16, 0, 0, 0, 0, 0,
      14, 0, 0, 0, 48, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 1, 0]
  preceding ++ .leaf 32 differentId ++ wire.slice 586 (wire.len - 586)

public def run : IO Unit := do
  check "two producer deltas with old, new and null indices" ((← observe wire) == expected)
  for split in [1:wire.len] do
    let rechunked := wire.slice 0 split ++ wire.slice split (wire.len - split)
    check s!"delta stream split at {split}" ((← observe rechunked) == expected)
  let matchesBudget ← observe wire {
    stream := { ipc := { batches := 5 }, entries := 5, totalRows := 15, wireBytes := 1584 }
    deltas := 2, dictionaryWork := 11 }
  check "exact shared budgets and EOS" (matchesBudget == expected)

  let denied ← observe wire { dictionaryWork := 1 }
  check "base slot work before allocation"
    (denied == ⟨expected.field, none, [], .failed 0 168 .dictionaryWorkLimit⟩)
  expectStop "first cumulative entry cap" wire (.failed 2 536 (.stream .entryLimit)) 1
    { stream := { entries := 3 } }
  expectStop "second cumulative entry cap" wire (.failed 5 1040 (.stream .entryLimit)) 4
    { stream := { entries := 4 } }
  expectStop "second cumulative work cap" wire (.failed 5 1040 .dictionaryWorkLimit) 4
    { dictionaryWork := 10 }
  expectStop "entry limit before truncated delta body" (wire.slice 0 1224)
    (.failed 5 1040 (.stream .entryLimit)) 4 { stream := { entries := 4 } }
  expectStop "work limit before truncated delta body" (wire.slice 0 1224)
    (.failed 5 1040 .dictionaryWorkLimit) 4 { dictionaryWork := 10 }
  expectStop "delta count limit" wire (.failed 5 1040 .deltaLimit) 4 { deltas := 1 }
  expectStop "record count excludes delta frames" wire (.failed 7 1408 (.stream .batchLimit)) 6
    { stream := { ipc := { batches := 4 } } }
  expectStop "rows aggregate across deltas" wire (.failed 7 1408 (.stream .rowLimit)) 6
    { stream := { totalRows := 14 } }
  check "wire cap covers complete carrier"
    (match read { stream := { wireBytes := 1583 } } wire with
      | .error .wireLimit => true
      | _ => false)

  let initialDelta := wire.slice 0 168 ++ wire.slice 536 (wire.len - 536)
  check "delta requires an admitted base"
    ((← observe initialDelta) == ⟨expected.field, none, [], .failed 0 168 .deltaWithoutBase⟩)
  let earlyRecord := wire.slice 0 168 ++ wire.slice 368 (wire.len - 368)
  check "record still requires an admitted base"
    ((← observe earlyRecord) == ⟨expected.field, none, [], .failed 0 168 (.stream .missingDictionary)⟩)
  expectStop "mismatched delta ID" wrongDeltaId (.failed 2 536 (.stream (.wrongId 0 7))) 1
  expectStop "non-delta update" (patch wire 603 1 0) (.failed 2 536 (.stream .replacement)) 1
  let refused ← observe replacement
  check "producer replacement preserves the preceding events and dictionary"
    (refused == ⟨expected.field, some [some "x"], [.record ⟨[some 0], [some "x"]⟩],
      .failed 2 512 (.stream .replacement)⟩)

  expectStop "delta node length must match" (patch wire 704 8 1)
    (.failed 2 536 (.stream (.body (.malformed .batchLayout)))) 1
  expectStop "delta offsets must be valid" (patch wire 728 4 0x80000000)
    (.failed 2 536 (.stream (.column (.malformed .stringOffsets)))) 1
  expectStop "invalid delta UTF-8" (patch wire 744 1 0xff)
    (.failed 2 536 (.stream (.column (.malformed .invalidUtf8)))) 1
  expectStop "partial delta leaves preceding events intact" (wire.slice 0 1232)
    (.failed 5 1040 (.stream (.body (.malformed .truncated)))) 4

  let recordTooSoon := patch wire 904 4 4
  expectStop "record cannot index a later delta" recordTooSoon
    (.failed 3 752 (.stream (.indexOutOfBounds 0 4 4))) 2
  expectStop "late negative valid index" (patch wire 1560 4 0xffffffff)
    (.failed 7 1408 (.stream (.negativeIndex 0 (-1)))) 6
  check "negative word in null index remains hidden"
    ((← observe (patch wire 1568 4 0xffffffff)) == expected)

  let emptyDelta := (patch (patch wire 1136 8 0) 1208 8 0).slice 0 1240 ++ wire.slice 1576 8
  check "zero-entry delta consumes a message ordinal"
    ((← observe emptyDelta) == { expected with
      events := expected.events.take 4 ++ [.append []], termination := .eos 1240 })
  expectStop "partial EOS" (wire.slice 0 1581)
    (.failed 8 1576 (.stream (.envelope (.malformed .truncated)))) 7
  expectStop "trailing bytes after EOS" (wire ++ .leaf 1 0)
    (.failed 8 1576 (.stream .trailingBytes)) 7
  check "schema-only EOS" ((← observe schemaOnly) == ⟨expected.field, none, [], .eos 168⟩)

  let patchedDelta := patch simpleDelta 856 4 0
  let appendToEmpty := emptyBase.slice 0 624 ++ patchedDelta.slice 512 (patchedDelta.len - 512)
  check "a loaded empty dictionary can receive an append"
    ((← observe appendToEmpty) == ⟨expected.field, some [],
      [.record ⟨[none, none], [none, none]⟩, .record ⟨[], []⟩,
        .append [some "y"], .record ⟨[some 0], [some "y"]⟩], .eos 976⟩)

  check "strict dictionary reader still refuses the first delta"
    (match Stream.read {} wire with
      | .ok trace =>
        trace.termination == .failed 2 536 .delta && trace.dictionary == expected.base &&
          trace.batches == [⟨[some 1, none, some 0], [some "", none, some "été"]⟩]
      | .error _ => false)
  check "ordinary reader still refuses dictionary Schema"
    (match readRows {} wire with | .error (.unsupported .dictionary) => true | _ => false)
  IO.println "Arrow IPC dictionary deltas: append observations, limits, lifecycle, and strict reader passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Tests
