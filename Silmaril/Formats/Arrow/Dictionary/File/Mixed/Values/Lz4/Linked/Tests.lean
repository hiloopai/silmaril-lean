module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Defs

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Tests

open Stream.Mixed.Values (ObservedColumn)

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def pack (bytes : ByteArray) : KBytes := BodyCompression.Internal.pack bytes.data.toList

private def wire : KBytes :=
  pack (include_bytes
    "../../../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-dictionary-values-lz4.arrow")

private def plain : KBytes :=
  pack (include_bytes
    "../../../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-dictionary-values-lz4-reference.arrow")

private def openIndex (source : KBytes) (limits : Limits := {}) : IO (Index limits source) :=
  match readIndex limits source with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"opening linked typed LZ4 file: {repr cause}")

private def checkReads {limits : Limits} {input : KBytes} (index : Index limits input)
    (expected : List Stream.Mixed.Values.Batch) : IO Unit := do
  check "linked sequential observations" (index.observe == ⟨expected, none⟩)
  for (batch, ordinal) in expected.zipIdx do
    check s!"linked indexed typed record {ordinal}" (match index.readBatchAt ordinal with
      | .ok (.some actual) => actual == batch
      | _ => false)
  check "linked beyond footer returns none" (match index.readBatchAt expected.length with
    | .ok none => true
    | _ => false)

public def run : IO Unit := do
  let linked ← openIndex wire
  let strict ← match Lz4.readIndex {} wire with
    | .ok index => pure index
    | .error cause => throw (IO.userError s!"opening independent typed LZ4 file: {repr cause}")
  let reference ← match Values.readIndex {} plain with
    | .ok index => pure index
    | .error cause => throw (IO.userError s!"opening plain typed file: {repr cause}")
  let expected := reference.observe.batches
  check "linked schema and footer parity" (linked.footer.fields == strict.footer.fields &&
    linked.footer.records == strict.footer.records && linked.footer.dictionaries == strict.footer.dictionaries)
  check "linked bases equal independent reader" (linked.bases == strict.bases && linked.bases == reference.bases)
  checkReads linked expected
  check "linked exact footer span" (linked.span.start == strict.span.start &&
    linked.span.length == strict.span.length && linked.footer == strict.footer)
  check "linked dictionary lookup" (match linked.bases.lookup 0, linked.bases.lookup 1 with
    | some ⟨.utf8, _⟩, some ⟨.int32, _⟩ => true
    | _, _ => false)
  let quota ← match readIndex { body.quota := ⟨0, 0⟩ } wire with
    | .ok _ => throw (IO.userError "zero linked quota unexpectedly accepted")
    | .error cause => pure cause
  check "linked quota refusal identifies first dictionary body"
    (match quota with
    | .budget (.dictionary 0) 392 .work _ _ => true
    | .body (.dictionary 0) 392 _ => true
    | _ => false)
  IO.println "Arrow IPC indexed typed linked LZ4: independent parity, footer spans, dictionary lookup and quota refusal passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Tests
