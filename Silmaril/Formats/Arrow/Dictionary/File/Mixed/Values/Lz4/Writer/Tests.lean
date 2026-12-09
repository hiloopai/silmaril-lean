module

import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Writer.Tests

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer.Tests

open Values.Writer (Input reference)

private def input : Input :=
  let shared := Stream.Mixed.Values.Lz4.Writer.Tests.input
  ⟨shared.columns, shared.records⟩

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits .uniformRuns input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"typed LZ4 file writer: {repr cause}")

private def wantFailure (label : String) (limits : Limits) (expected : Error) : IO Unit :=
  match emit limits .uniformRuns input with
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)

public def run (directory : Option System.FilePath) : IO Unit := do
  let wire ← write input
  let tight : Limits := {
    typed.work := 4250
    typed.dictionaryBytes := 128
    typed.file := {
      entries := 8
      totalRows := 32
      wireBytes := wire.len
      ipc := { fields := 4, batches := 2, rows := 32, bodyBytes := 408 } }
    body := { buffers := 9, bodyBytes := 408, bufferBytes := 154, compressedBytes := 26, expandedBytes := 582 }
    physicalBytes := 552 }
  let exact ← write input tight
  check "exact cumulative file and codec caps preserve bytes" (wire.beq exact)
  let .ok index := Lz4.readIndex tight exact | throw (IO.userError "public LZ4 index refused exact limits")
  let some batches := reference input | throw (IO.userError "typed reference expansion")
  check "normalized compression feature, schema and full bases"
    (index.footer.compressedBody && index.footer.fields == input.fields && index.bases == input.bases)
  let .ok (.metadata size) := readEnvelope tight.typed.file.ipc exact 8
    | throw (IO.userError "embedded schema envelope")
  let .ok (feature, fields) := readMixedValueLz4Schema tight.typed.file.ipc (exact.slice 16 size)
    | throw (IO.userError "embedded schema payload")
  check "the original opening schema advertises the same feature and fields"
    (feature && fields == input.fields)
  let start := 16 + size
  check "dictionary and record footer lengths and original ordered extents"
    (index.footer.dictionaries == [⟨start, 208, 40⟩, ⟨start + 248, 224, 88⟩] &&
      index.footer.records == [⟨start + 560, 328, 408⟩, ⟨start + 1296, 328, 16⟩] &&
      index.span.start == start + 1648)
  for ordinal in [1, 0, 2] do
    let .ok selected := index.readBatchAt ordinal | throw (IO.userError s!"selected record {ordinal}")
    check s!"footer ordinal {ordinal} agrees with reference" (selected == batches[ordinal]?)
  check "sequential projection agrees with the selected records" (index.observe == ⟨batches, none⟩)
  let .dictionary intIndices intValues := (index.observe.batches.headD [])[1]?.getD (.plain [])
    | throw (IO.userError "numeric dictionary column")
  let .dictionary nameIndices nameValues := (index.observe.batches.headD [])[3]?.getD (.plain [])
    | throw (IO.userError "string dictionary column")
  check "original null slots differ from live slots selecting null, including the required field"
    (intIndices[1]? == some (some 1) && intIndices[2]? == some none &&
      intValues.cells[1]? == some none && intValues.cells[2]? == some none &&
      nameIndices[0]? == some (some 1) && nameValues.cells[0]? == some none)

  wantFailure "exact cumulative physical cap" { tight with physicalBytes := 551 }
    (.frame (.record 1) (.limit 1 .physicalBytes 16 15))
  wantFailure "exact cumulative expansion cap" { tight with body.expandedBytes := 581 }
    (.frame (.record 1) (.limit 1 .expandedBytes 4 3))
  wantFailure "exact cumulative wire cap" { tight with typed.file.wireBytes := wire.len - 1 }
    (.frame (.record 1) (.limit 1 .wireBytes 344 343))
  wantFailure "indexed work includes both scans and the expansion" { tight with typed.work := 4249 }
    (.frame (.record 1) (.limit 1 .work 694 693))
  let .error workError := Lz4.readIndex { tight with typed.work := 4249 } exact
    | throw (IO.userError "indexed reader accepted one-under work")
  check "the indexed writer charges the same work as the reader"
    (workError == .budget (.record 1) (start + 1296) .work 694 693)
  wantFailure "physical dictionary cap spans both bases" { tight with typed.dictionaryBytes := 127 }
    (.frame (.dictionary 1) (.buffer 1 (.limit 2 .bodyBytes 88 87)))
  wantFailure "per-body compressed payload cap" { tight with body.compressedBytes := 25 }
    (.frame (.dictionary 1) (.buffer 1 (.limit 2 .compressedBytes 26 25)))
  let .ok plain := Values.Writer.emit {} input | throw (IO.userError "uncompressed typed comparison emission")
  let .ok plainIndex := Values.readIndex {} plain | throw (IO.userError "uncompressed typed comparison read")
  check "uncompressed typed file agrees in schema, bases, slots and expanded batches"
    (plainIndex.footer.fields == index.footer.fields && plainIndex.bases == index.bases &&
      plainIndex.observe.batches == index.observe.batches)
  if let some path := directory then
    IO.FS.writeBinFile (path / "typed-lz4-file-writer.arrow") exact.toByteArray
    IO.FS.writeBinFile (path / "typed-lz4-file-writer-plain.arrow") plain.toByteArray
  IO.println "Arrow IPC typed LZ4 file writer: exact footer, indexed slots, codec and cumulative limits passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer.Tests
