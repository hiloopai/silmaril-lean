module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Delta.Defs

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Delta.Tests

private def pack (bytes : ByteArray) : KBytes := BodyCompression.Internal.pack bytes.data.toList

private def producer : KBytes :=
  pack (include_bytes
    "../../../../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-dictionary-value-deltas-lz4.arrow")

private def reordered : KBytes :=
  pack (include_bytes
    "../../../../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-dictionary-value-deltas-lz4-reordered.arrow")

private def control : KBytes :=
  pack (include_bytes
    "../../../../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-dictionary-value-deltas-lz4-linked-control.arrow")

private def tight : Limits := {
  typed.many.file.wireBytes := 6138
  typed.many.work := 24385
  typed.deltas := 3
  physicalBytes := 2880
  body.body.expandedBytes := 9934
  body.quota := ⟨44, 12312⟩ }

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def openIndex (source : KBytes) (limits : Limits := tight) : IO (Index limits source) :=
  match readIndex limits source with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"opening linked typed LZ4 delta file: {repr cause}")

private def parity (source reference : KBytes) (limits : Limits := tight) : IO Unit := do
  let index ← openIndex source limits
  let .ok strict := Lz4.Delta.readIndex {} reference
    | throw (IO.userError "open independent reference")
  let expected := strict.observe.batches
  check "same footer, typed update events and final dictionaries"
    (index.footer == strict.footer && index.events == strict.events && index.dictionaries == strict.dictionaries)
  check "all sequential records fit the exact shared limits"
    (expected.length == 4 && strict.observe.failure.isNone && index.observe == ⟨expected, none⟩)
  for ordinal in [3, 1, 0, 2, 4] do
    check s!"direct read at footer ordinal {ordinal}"
      ((index.readBatchAt ordinal).toOption == some expected[ordinal]?)

private def expectError (label : String) (limits : Limits) (expected : OpenError) : IO Unit :=
  match readIndex limits control with
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly accepted")
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)

public def run : IO Unit := do
  parity producer producer { tight with typed.many.work := 24401 }
  parity control reordered
  let index ← openIndex control
  let [baseText, baseInt, lastInt, appendText, firstInt] := index.events
    | throw (IO.userError "expected ordered bases and appends")
  check "same-ID appends use dictionary-footer order despite physical placement"
    (index.events.map (fun e => (e.id, e.delta)) == [(1, false), (0, false), (0, true), (1, true), (0, true)] &&
      (index.dictionaries.lookup 0).any (fun col =>
        col.cells == baseInt.values.cells ++ lastInt.values.cells ++ firstInt.values.cells) &&
      (index.dictionaries.lookup 1).any (fun col =>
        col.cells == baseText.values.cells ++ appendText.values.cells) &&
      index.footer.dictionaries.map (·.offset) == [2480, 3960, 1304, 4192, 2776])
  let .ok (some [_, .dictionary slots ints, _, _]) := index.readBatchAt 1
    | throw (IO.userError "missing earliest physical record")
  check "earliest physical record uses final dictionary, including both appends"
    (index.footer.records.map (·.offset) == [1568, 392, 4592, 3048] &&
      slots.take 4 == [some 66, some 113, none, some 2] &&
      ints.cells.take 4 == [some (.int32 2147483647), some (.int32 7), none, some (.int32 11)])
  expectError "one-under physical bytes" { tight with physicalBytes := 2879 }
    (.indexed (.budget (.record 3) 3048 .physicalBytes 592 591))
  expectError "one-under expanded bytes" { tight with body.body.expandedBytes := 9933 }
    (.indexed (.budget (.record 3) 3048 .expandedBytes 2292 2291))
  expectError "one-under structural and expansion work" { tight with typed.many.work := 24384 }
    (.indexed (.budget (.record 3) 3048 .work 4118 4117))
  expectError "one-under counted blocks" { tight with body.quota.blocks := 43 }
    (.indexed (.body (.record 3) 3048 (.buffer (.linkedFrame 8 .blockLimit))))
  expectError "one-under counted work" { tight with body.quota.work := 12311 }
    (.indexed (.body (.record 3) 3048 (.buffer (.linkedFrame 8 .workLimit))))

  -- Damage the first linked payload header in footer record one.
  let bad ← openIndex (pack (control.toByteArray.set! 726 0))
  let err : Linked.BatchError := ⟨392, .buffer (.linkedFrame 0 (.frame .headerChecksum))⟩
  let batches := index.observe.batches
  check "localized checksum refusal preserves prefix and offset"
    (bad.observe == ⟨batches.take 1, some err⟩ &&
      (match bad.readBatchAt 1 with | .error actual => actual == err | _ => false) &&
      (bad.readBatchAt 2).toOption == some batches[2]?)
  let replacement := pack (producer.toByteArray.set! 1903 0)
  check "a second full dictionary remains a lifecycle refusal" (match readIndex {} replacement with
    | .error (.lifecycle (.dictionary 2 1832 (.replacement 0))) => true
    | _ => false)
  check "base-only opening still refuses appends" (match Linked.readIndex {} producer with
    | .error (.file (.block (.dictionary 2) 1832 (.message .delta))) => true
    | _ => false)
  check "strict reader still refuses linked frames" (match Lz4.Delta.readIndex {} control with
    | .error (.indexed (.body (.dictionary 0) 2480 (.buffer (.descriptor 0 (.frame .flags))))) => true
    | _ => false)
  IO.println "Arrow IPC indexed linked LZ4 deltas: mixed dispatch, footer lookup, exact allowances and localized refusal passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Delta.Tests
