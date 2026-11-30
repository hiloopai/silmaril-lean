module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.File.Defs

namespace Silmaril.Formats.Arrow.Dictionary.File.Tests

open Silmaril Silmaril.Formats.Arrow

private def baseBytes : ByteArray :=
  include_bytes "../../../../../tests/formats/arrow-ipc/dictionary/file-base.arrow"

private def emptyBytes : ByteArray :=
  include_bytes "../../../../../tests/formats/arrow-ipc/dictionary/file-empty.arrow"

private def deltaBytes : ByteArray :=
  include_bytes "../../../../../tests/formats/arrow-ipc/dictionary/file-delta.arrow"

public def fixtures : List (String × ByteArray) :=
  [("dictionary/file-base.arrow", baseBytes), ("dictionary/file-empty.arrow", emptyBytes),
    ("dictionary/file-delta.arrow", deltaBytes)]

private def packed (bytes : ByteArray) : KBytes :=
  .leaf bytes.size (KBytes.leVal bytes.data.toList)

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  let bytes := ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, index) => data.set! (offset + index) byte) input.toByteArray
  packed bytes

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def openIndex (input : KBytes) (limits : Limits := {}) : IO (Index limits input) :=
  match readIndex limits input with
  | .ok index => pure index
  | .error error => throw (IO.userError s!"dictionary file index: {repr error}")

private def expectOpenError (label : String) (input : KBytes) (expected : OpenError)
    (limits : Limits := {}) : IO Unit :=
  match readIndex limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly accepted")

private def expected : List Stream.Batch :=
  [⟨[some 2, some 0, none, some 3, some 1, some 0],
      [none, some "é", none, some "😀", some "", some "é"]⟩,
    ⟨[], []⟩, ⟨[some 3, none, some 0], [some "😀", none, some "é"]⟩]

private def checkLookup {limits : Limits} {input : KBytes} (label : String)
    (index : Index limits input) (n : Nat) : IO Unit :=
  match index.readBatchAt n with
  | .ok actual => check label (actual == expected[n]?)
  | .error error => throw (IO.userError s!"{label}: {repr error}")

private def expectBatchError (label : String) (input : KBytes) (n : Nat)
    (error : BatchError) : IO Unit := do
  let index ← openIndex input
  let .error actual := index.readBatchAt n
    | throw (IO.userError s!"{label}: indexed lookup unexpectedly succeeded")
  check s!"{label}: expected {repr error}, got {repr actual}" (actual == error)
  check s!"{label}: ordered prefix and first error" (index.observe == ⟨expected.take n, some error⟩)
  for i in [n + 1:expected.length] do
    checkLookup s!"{label}: later record {i} remains readable" index i

/-- Move the base after the first record and update the two absolute offsets. -/
private def lateBase (input : KBytes) : KBytes :=
  let swapped := input.slice 0 176 ++ input.slice 392 176 ++ input.slice 176 216 ++
    input.slice 568 (input.len - 568)
  patch (patch swapped 984 8 352) 904 8 176

/-- Reclassify the second dictionary as a record in the footer. The wire
message and its checked extents stay intact. -/
private def updateAsRecord (input : KBytes) : KBytes :=
  let footer := patch (patch input 972 4 1) 912 4 (1156 - 912)
  let records := input.slice 920 24 ++ input.slice 1000 24 ++ input.slice 944 24
  footer.slice 0 1152 ++ .leaf 8 (3 * 2^32) ++ records ++ .leaf 4 352 ++
    input.slice (input.len - 6) 6

public def run : IO Unit := do
  let base := packed baseBytes
  let index ← openIndex base
  check "dictionary file schema and original block descriptors"
    (index.footer.field == ⟨"label", true, 0, true⟩ && index.schemaEnd == 176 &&
      index.span.start == 864 && index.footer.dictionary == ⟨176, 176, 40⟩ &&
      index.footer.records == [⟨392, 144, 32⟩, ⟨568, 120, 0⟩, ⟨688, 144, 24⟩])
  check "dictionary file values" (index.dictionary.toList == [some "é", some "", none, some "😀"])
  for n in [2, 0, 3, 1, 10] do
    checkLookup s!"dictionary file lookup {n}" index n
  check "dictionary file ordered observation" (index.observe == ⟨expected, none⟩)
  let moved ← openIndex (lateBase base)
  check "dictionary can follow a record physically" (moved.observe == index.observe)
  let empty ← openIndex (packed emptyBytes) { entries := 0, totalRows := 2 }
  check "empty base and all-null indices"
    (empty.dictionary.isEmpty && empty.observe == ⟨[⟨[none, none], [none, none]⟩, ⟨[], []⟩], none⟩)
  let hidden ← openIndex (patch base 552 4 0xffffffff)
  check "null index hides its physical word" (hidden.observe == index.observe)
  for split in [1:base.len] do
    let rechunked ← openIndex (base.slice 0 split ++ base.slice split (base.len - split))
    check s!"rechunked dictionary file at {split}" (rechunked.observe == index.observe)

  expectBatchError "late negative index" (patch base 848 4 0xffffffff) 2 ⟨688, .negativeIndex 2 (-1)⟩
  expectBatchError "early out of range" (patch base 544 4 4) 0 ⟨392, .indexOutOfBounds 0 4 4⟩
  expectBatchError "late validity and null count disagreement" (patch base 832 1 7) 2
    ⟨688, .column (.malformed .validityBitmap)⟩
  expectBatchError "early missing buffer descriptor" (patch base 476 4 1) 0
    ⟨392, .body (.malformed .batchLayout)⟩

  expectOpenError "dictionary descriptor offset" (patch base 984 8 184)
    (.descriptor .dictionary 184 (.malformed .batchLayout))
  expectOpenError "record descriptor overlap" (patch base 928 8 560)
    (.descriptor (.record 1) 560 (.malformed .batchLayout))
  expectOpenError "negative dictionary offset" (patch base 984 8 (2^63)) (.footer (.malformed .flatbuffer))
  expectOpenError "dictionary metadata extent" (patch (patch base 992 4 184) 1000 8 32)
    (.descriptor .dictionary 176 (.malformed .metadataLength))
  expectOpenError "record metadata extent" (patch (patch base 912 4 152) 920 8 24)
    (.descriptor (.record 0) 392 (.malformed .metadataLength))
  expectOpenError "dictionary wire body extent" (patch base 216 8 32)
    (.descriptor .dictionary 176 (.malformed .bodyLength))
  expectOpenError "late record wire body extent" (patch base 728 8 16)
    (.descriptor (.record 2) 688 (.malformed .bodyLength))
  expectOpenError "dictionary vector extent" (patch base 980 4 0xffffffff) (.footer (.malformed .flatbuffer))
  expectOpenError "record vector extent" (patch base 900 4 0xffffffff) (.footer (.malformed .flatbuffer))
  expectOpenError "missing dictionary descriptor" (patch base 980 4 0) (.footer (.unsupported .dictionary))
  expectOpenError "missing record descriptors" (patch base 900 4 0)
    (.eos 392 (.malformed .trailingBytes))
  expectOpenError "embedded and footer schemas disagree" (patch base 116 1 0x58)
    (.schema (.malformed .schemaOrder))
  expectOpenError "missing EOS" (patch base 860 4 8) (.eos 856 (.malformed .trailingBytes))

  let delta := packed deltaBytes
  expectOpenError "producer file with a delta" delta (.footer (.unsupported .dictionary))
  expectOpenError "delta listed as a record" (updateAsRecord delta) (.block (.record 1) 520 .delta)
  expectOpenError "replacement listed as a record" (updateAsRecord (patch delta 587 1 0))
    (.block (.record 1) 520 .replacement)
  expectOpenError "file wire cap" base .wireLimit { wireBytes := base.len - 1 }
  expectOpenError "file source shape" (.leaf 4097 0) .sourceRepresentation
  expectOpenError "footer byte cap" base (.footer (.limit .metadataBytes)) { ipc.metadataBytes := 271 }
  expectOpenError "base body byte cap" base (.block .dictionary 176 (.body (.limit .bodyBytes)))
    { ipc.bodyBytes := 39 }
  expectOpenError "dictionary entries cap" base (.block .dictionary 176 .entryLimit) { entries := 3 }
  expectOpenError "record count cap" base (.footer (.limit .batches)) { ipc.batches := 2 }
  expectOpenError "record row cap" base (.block (.record 0) 392 (.metadata (.limit .rows)))
    { ipc.rows := 5 }
  expectOpenError "aggregate row cap" base (.block (.record 2) 688 .rowLimit) { totalRows := 8 }
  IO.println "Arrow IPC V5 dictionary files: typed lookup, ordered prefix, descriptors and budgets passed"

end Silmaril.Formats.Arrow.Dictionary.File.Tests
