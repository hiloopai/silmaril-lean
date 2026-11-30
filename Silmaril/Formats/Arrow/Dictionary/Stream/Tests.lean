module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Tests

open Silmaril Silmaril.Formats.Arrow

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def packed (bytes : ByteArray) : KBytes :=
  .leaf bytes.size (KBytes.leVal bytes.data.toList)

private def base : KBytes :=
  packed (include_bytes "../../../../../tests/formats/arrow-ipc/dictionary/base.arrows")
private def emptyDict : KBytes :=
  packed (include_bytes "../../../../../tests/formats/arrow-ipc/dictionary/empty-dictionary.arrows")
private def schemaOnly : KBytes :=
  packed (include_bytes "../../../../../tests/formats/arrow-ipc/dictionary/schema-only.arrows")
private def delta : KBytes :=
  packed (include_bytes "../../../../../tests/formats/arrow-ipc/dictionary/delta.arrows")
private def replacement : KBytes :=
  packed (include_bytes "../../../../../tests/formats/arrow-ipc/dictionary/replacement.arrows")
private def int16 : KBytes :=
  packed (include_bytes "../../../../../tests/formats/arrow-ipc/dictionary/int16.arrows")
private def plain : KBytes :=
  packed (include_bytes "../../../../../tests/formats/arrow-ipc/nullable-int32-utf8.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  let bytes := ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, index) => data.set! (offset + index) byte) input.toByteArray
  packed bytes

private def observe (input : KBytes) (limits : Dictionary.Stream.Limits := {}) : IO Trace :=
  match Dictionary.Stream.read limits input with
  | .ok trace => pure trace
  | .error err => throw (IO.userError s!"opening stream: {repr err}")

private def expectStop (label : String) (input : KBytes) (termination : Termination)
    (complete : Nat) (limits : Dictionary.Stream.Limits := {}) : IO Unit := do
  let trace ← observe input limits
  check s!"{label}: expected {repr termination}, got {repr trace.termination}"
    (trace.termination == termination)
  check (label ++ " completed prefix") (trace.batches.length == complete)

private def expectOpenError (label : String) (input : KBytes) (error : OpenError)
    (limits : Dictionary.Stream.Limits := {}) : IO Unit :=
  check label (match Dictionary.Stream.read limits input with
    | .error actual => actual == error
    | .ok _ => false)

private def expected : Trace :=
  ⟨⟨"label", true, 0, true⟩, some [some "é", some "", none, some "😀"],
    [⟨[some 2, some 0, none, some 3, some 1, some 0],
        [none, some "é", none, some "😀", some "", some "é"]⟩,
      ⟨[], []⟩, ⟨[some 3, none, some 0], [some "😀", none, some "é"]⟩], .eos 848⟩

/-- Extend the pinned Schema metadata with a DictionaryEncoding object whose
only explicit member is the signed id. The Int32 type uses the IDL default. -/
private def schemaWithSignedId (input : KBytes) : KBytes :=
  let schema := patch (patch (input.slice 0 168) 4 4 184) 92 4 84
  let encoding : KBytes :=
    .leaf 24 (KBytes.leVal [6, 0, 16, 0, 8, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0,
      0xf9, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff])
  schema ++ encoding ++ input.slice 168 (input.len - 168)

public def run : IO Unit := do
  let original ← observe base
  check "producer observation" (original == expected)
  for split in [1:base.len] do
    let rechunked := base.slice 0 split ++ base.slice split (base.len - split)
    let trace ← observe rechunked
    check s!"dictionary stream split at {split}" (trace == expected)
  let hidden ← observe (patch base 544 4 0xffffffff)
  check "negative word in null index slot is hidden" (hidden == expected)
  let empty ← observe emptyDict
  check "empty dictionary and all-null record"
    (empty == ⟨expected.field, some [], [⟨[none, none], [none, none]⟩, ⟨[], []⟩], .eos 624⟩)
  let schema ← observe schemaOnly { ipc := { batches := 0 }, entries := 0, totalRows := 0 }
  check "schema-only EOS" (schema == ⟨expected.field, none, [], .eos 168⟩)
  let signed ← observe (schemaWithSignedId schemaOnly)
  check "signed ID and default signed Int32"
    (signed == ⟨⟨"label", true, -7, false⟩, none, [], .eos 192⟩)
  expectStop "wrong dictionary ID" (schemaWithSignedId base) (.failed 0 192 (.wrongId (-7) 0)) 0

  expectStop "producer delta" delta (.failed 2 512 .delta) 1
  expectStop "producer replacement" replacement (.failed 2 512 .replacement) 1
  let refused ← observe replacement
  check "replacement retains the original dictionary and rows"
    (refused.dictionary == some [some "x"] && refused.batches == [⟨[some 0], [some "x"]⟩])
  let deltaBeforeBase := delta.slice 0 168 ++ delta.slice 512 (delta.len - 512)
  expectStop "initial delta" deltaBeforeBase (.failed 0 168 .delta) 0
  let missing := base.slice 0 168 ++ base.slice 384 (base.len - 384)
  expectStop "record before dictionary" missing (.failed 0 168 .missingDictionary) 0
  let schemaRepeated := base.slice 0 168 ++ base
  expectStop "repeated schema" schemaRepeated (.failed 0 168 (.metadata (.malformed .schemaOrder))) 0
  expectOpenError "unsupported dictionary index width" int16 (.schema (.unsupported .fieldInteger))

  expectStop "negative valid index" (patch base 832 4 0xffffffff) (.failed 3 680 (.negativeIndex 0 (-1))) 2
  expectStop "index equal to dictionary size" (patch base 536 4 4)
    (.failed 1 384 (.indexOutOfBounds 0 4 4)) 0
  expectStop "valid index into empty dictionary" (patch (patch emptyDict 488 1 1) 480 8 1)
    (.failed 1 344 (.indexOutOfBounds 0 0 0)) 0
  expectStop "null index in required field" (patch base 82 1 0)
    (.failed 1 384 (.body (.malformed .batchLayout))) 0
  expectStop "index validity/count mismatch" (patch base 528 1 0x3f)
    (.failed 1 384 (.column (.malformed .validityBitmap))) 0
  expectStop "dictionary validity/count mismatch" (patch base 344 1 0x0f)
    (.failed 0 168 (.column (.malformed .validityBitmap))) 0
  expectStop "invalid dictionary UTF-8" (patch base 376 1 0xff)
    (.failed 0 168 (.column (.malformed .invalidUtf8))) 0
  expectStop "negative dictionary offset" (patch base 356 4 0x80000000)
    (.failed 0 168 (.column (.malformed .stringOffsets))) 0

  expectStop "late body cutoff" (base.slice 0 840) (.failed 3 680 (.body (.malformed .truncated))) 2
  expectStop "late metadata cutoff" (base.slice 0 800) (.failed 3 680 (.envelope (.malformed .truncated))) 2
  expectStop "marker missing" (base.slice 0 848) (.failed 4 848 (.envelope (.malformed .truncated))) 3
  expectStop "marker truncated" (base.slice 0 852) (.failed 4 848 (.envelope (.malformed .truncated))) 3
  expectStop "bytes after EOS" (base ++ .leaf 1 0) (.failed 4 848 .trailingBytes) 3
  expectOpenError "missing schema" (base.slice 848 8) (.envelope (.malformed .schemaOrder))

  expectStop "dictionary entry limit" base (.failed 0 168 .entryLimit) 0 { entries := 3 }
  expectStop "aggregate rows" base (.failed 3 680 .rowLimit) 2 { totalRows := 8 }
  expectStop "record count" base (.failed 3 680 .batchLimit) 2 { ipc := { batches := 2 } }
  expectStop "per-message metadata bytes" base (.failed 0 168 (.envelope (.limit .metadataBytes))) 0
    { ipc := { metadataBytes := 160 } }
  expectStop "per-message body bytes" base (.failed 0 168 (.body (.limit .bodyBytes))) 0
    { ipc := { bodyBytes := 39 } }
  expectStop "per-message rows" base (.failed 1 384 (.metadata (.limit .rows))) 0
    { ipc := { rows := 5 } }
  expectStop "exact aggregate limits" base (.eos 848) 3
    { ipc := { batches := 3 }, wireBytes := 856, entries := 4, totalRows := 9 }
  expectOpenError "aggregate wire bytes" base .wireLimit { wireBytes := 855 }
  expectOpenError "bad source representation" (.node base.len base KBytes.empty) .sourceRepresentation

  check "ordinary stream refuses dictionary schema"
    (match readStream {} base with | .error (.unsupported .dictionary) => true | _ => false)
  check "ordinary row reader refuses dictionary schema"
    (match readRows {} base with | .error (.unsupported .dictionary) => true | _ => false)
  check "ordinary metadata reader refuses DictionaryBatch"
    (match readMessage {} (base.slice 176 168) with
      | .error (.unsupported (.messageKind 2)) => true
      | _ => false)
  check "ordinary reader still accepts its plain stream" (readRows {} plain).isOk
  expectOpenError "dictionary profile requires its single field" plain (.schema (.unsupported .dictionary))
  IO.println "Arrow IPC dictionary stream: producer readback, prefix failures, limits and ordinary reader passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Tests
