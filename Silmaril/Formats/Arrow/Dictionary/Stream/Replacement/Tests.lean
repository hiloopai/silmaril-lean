module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Tests

open Silmaril Silmaril.Formats.Arrow

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def packed (bytes : ByteArray) : KBytes :=
  .leaf bytes.size (KBytes.leVal bytes.data.toList)

private def wire : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/replacement-and-delta.arrows")

private def simpleReplacement : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/replacement.arrows")

private def schemaOnly : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/schema-only.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun bytes (byte, index) => bytes.set! (offset + index) byte) input.toByteArray

private def observe (input : KBytes) (limits : Limits := {}) : IO Trace :=
  match read limits input with
  | .ok trace => pure trace
  | .error err => throw (IO.userError s!"opening replacement stream: {repr err}")

private def expected : Trace :=
  ⟨⟨"label", true, 0, true⟩, some [some "old", some "gone", some "retired"],
    [.record 0 ⟨[some 0, some 2, none], [some "old", some "retired", none]⟩,
      .dictionary .replace [some "néw"],
      .record 1 ⟨[some 0, none], [some "néw", none]⟩,
      .dictionary .append [none, some "雪"],
      .record 1 ⟨[some 2, some 1, some 0], [some "雪", none, some "néw"]⟩,
      .dictionary .replace [some "last", some "tail"],
      .record 2 ⟨[some 1, some 0, none], [some "tail", some "last", none]⟩], .eos 1640⟩

private def expectStop (label : String) (input : KBytes) (termination : Termination)
    (complete : Nat) (limits : Limits := {}) : IO Unit := do
  let trace ← observe input limits
  check s!"{label}: expected {repr termination}, got {repr trace.termination}"
    (trace.termination == termination)
  check (label ++ " completed prefix")
    (trace.events == expected.events.take complete && trace.base == expected.base)

/-- Insert a Schema object with a one-element features vector. It refers to
the original fields vector. The producer left the features vector absent. -/
private def withFeature (feature : Nat) : KBytes :=
  let preceding := patch (patch (wire.slice 0 36) 4 4 200) 32 4 16
  let schema := .leaf 40 (KBytes.leVal
    ([12, 0, 12, 0, 0, 0, 4, 0, 0, 0, 8, 0,
      12, 0, 0, 0, 40, 0, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0] ++
      KBytes.unpack 8 feature ++ [0, 0, 0, 0]))
  preceding ++ schema ++ wire.slice 36 (wire.len - 36)

/-- Substitute a full DictionaryBatch table with a different ID and the
same nested RecordBatch. -/
private def wrongReplacementId : KBytes :=
  let preceding := patch (wire.slice 0 592) 548 4 192
  let dictionary := .leaf 24 (KBytes.leVal
    [8, 0, 16, 0, 8, 0, 4, 0, 8, 0, 0, 0, 40, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0])
  preceding ++ dictionary ++ wire.slice 592 (wire.len - 592)

public def run : IO Unit := do
  check "producer replacement, append, replacement" ((← observe wire) == expected)
  for split in [1:wire.len] do
    check s!"replacement stream split at {split}"
      ((← observe (wire.slice 0 split ++ wire.slice split (wire.len - split))) == expected)
  let exactLimits ← observe wire {
    stream := { ipc := { batches := 4 }, entries := 3, totalRows := 11, wireBytes := 1648 }
    updates := 3, decodedEntries := 8, dictionaryWork := 15 }
  check "exact stream, active-entry and cumulative budgets" (exactLimits == expected)
  check "schema-only exact EOS" ((← observe schemaOnly) == ⟨expected.field, none, [], .eos 168⟩)
  check "simple producer replacement preserves prior interpretation"
    ((← observe simpleReplacement) == ⟨expected.field, some [some "x"],
      [.record 0 ⟨[some 0], [some "x"]⟩, .dictionary .replace [some "y"],
        .record 1 ⟨[some 0], [some "y"]⟩], .eos 856⟩)

  let advertised := withFeature 1
  check "DICTIONARY_REPLACEMENT feature admitted by the replacement reader"
    ((← observe advertised) == { expected with termination := .eos 1680 })
  check "compression feature remains outside the profile"
    (match read {} (withFeature 2) with
      | .error (.schema (.unsupported .schemaFeatures)) => true
      | _ => false)
  check "strict reader refuses the advertised feature"
    (match Stream.read {} advertised with
      | .error (.schema (.unsupported .schemaFeatures)) => true
      | _ => false)
  check "delta-only reader refuses the advertised feature"
    (match Delta.read {} advertised with
      | .error (.schema (.unsupported .schemaFeatures)) => true
      | _ => false)

  let noBase := wire.slice 0 168 ++ wire.slice 896 (wire.len - 896)
  check "initial delta requires a base"
    ((← observe noBase) == ⟨expected.field, none, [], .failed 0 168 .deltaWithoutBase⟩)
  let missing := wire.slice 0 168 ++ wire.slice 376 (wire.len - 376)
  check "record before first full dictionary"
    ((← observe missing) == ⟨expected.field, none, [], .failed 0 168 (.stream .missingDictionary)⟩)
  check "base debits cumulative decode budget"
    ((← observe wire { decodedEntries := 2 }) ==
      ⟨expected.field, none, [], .failed 0 168 .decodedEntriesLimit⟩)
  expectStop "replacement does not reset decoded entries" (wire.slice 0 1448)
    (.failed 6 1272 .decodedEntriesLimit) 5 { decodedEntries := 7 }
  expectStop "replacement does not reset slot work" (wire.slice 0 1448)
    (.failed 6 1272 .dictionaryWorkLimit) 5 { dictionaryWork := 14 }
  expectStop "replacement and append share update cap" wire (.failed 6 1272 .updateLimit) 5 { updates := 2 }
  expectStop "active size cap applies to the replaced dictionary" (patch wire 1360 8 4)
    (.failed 6 1272 (.stream .entryLimit)) 5 { stream := { entries := 3 } }
  expectStop "rows stay cumulative across generations" wire (.failed 7 1472 (.stream .rowLimit)) 6
    { stream := { totalRows := 10 } }

  expectStop "mismatched replacement ID" wrongReplacementId (.failed 2 544 (.stream (.wrongId 0 7))) 1
  expectStop "replacement must validate as the declared layout" (patch wire 704 8 2)
    (.failed 2 544 (.stream (.body (.malformed .batchLayout)))) 1
  expectStop "replacement must decode as Utf8" (patch wire 728 1 0xff)
    (.failed 2 544 (.stream (.column (.malformed .invalidUtf8)))) 1
  expectStop "late partial replacement stays outside the prefix" (wire.slice 0 1456)
    (.failed 6 1272 (.stream (.body (.malformed .truncated)))) 5
  expectStop "earlier dictionary index unavailable after shrink" (patch wire 888 4 2)
    (.failed 3 736 (.stream (.indexOutOfBounds 0 2 1))) 2
  expectStop "late index from prior generation refused" (patch wire 1624 4 2)
    (.failed 7 1472 (.stream (.indexOutOfBounds 0 2 2))) 6
  expectStop "late negative valid index" (patch wire 1624 4 0xffffffff)
    (.failed 7 1472 (.stream (.negativeIndex 0 (-1)))) 6
  check "unobserved negative index remains hidden"
    ((← observe (patch wire 1632 4 0xffffffff)) == expected)
  expectStop "missing EOS" (wire.slice 0 1640)
    (.failed 8 1640 (.stream (.envelope (.malformed .truncated)))) 7
  expectStop "trailing bytes after EOS" (wire ++ .leaf 1 0)
    (.failed 8 1640 (.stream .trailingBytes)) 7

  check "strict dictionary reader refuses producer replacement"
    (match Stream.read {} wire with
      | .ok trace =>
        trace.termination == .failed 2 544 .replacement && trace.dictionary == expected.base &&
          trace.batches == [⟨[some 0, some 2, none], [some "old", some "retired", none]⟩]
      | .error _ => false)
  check "delta-only reader refuses producer replacement"
    (match Delta.read {} wire with
      | .ok trace =>
        trace.termination == .failed 2 544 (.stream .replacement) && trace.base == expected.base &&
          trace.events == [.record ⟨[some 0, some 2, none], [some "old", some "retired", none]⟩]
      | .error _ => false)
  check "ordinary reader still refuses dictionary Schema"
    (match readRows {} wire with | .error (.unsupported .dictionary) => true | _ => false)
  IO.println "Arrow IPC dictionary replacement: generations, cumulative caps, EOS and prior readers passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Tests
