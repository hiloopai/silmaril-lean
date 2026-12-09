module

import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Writer.Tests

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Writer.Tests

open Values.Writer (Input reference)

private def input : Input :=
  let shared := Stream.Mixed.Values.Lz4.Writer.Tests.input
  ⟨shared.columns, shared.records⟩

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits .uniformRuns input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"typed ZSTD file writer: {repr cause}")

private def wantFailure (label : String) (limits : Limits) (expected : Error) : IO Unit :=
  match emit limits .uniformRuns input with
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)

public def run (directory : Option System.FilePath) : IO Unit := do
  let wire ← write input
  let tight : Limits := {
    typed.work := 4250
    typed.dictionaryBytes := 112
    typed.file := {
      entries := 8
      totalRows := 32
      wireBytes := wire.len
      ipc := { fields := 4, batches := 2, rows := 32, bodyBytes := 392 } }
    body := {
      observation := { totalRows := 40, totalCells := 136 }
      schemaNameBytes := 20
      bufferBytes := 141
      compressedBytes := 26
      expandedBytes := 582
      zstdWindow := 128
      blocks := 2
      historyWork := 0
      entropyWork := 0
      commandsPerBlock := 0 }
    physicalBytes := 520 }
  let exact ← write input tight
  check "exact cumulative file and codec caps preserve bytes" (wire.beq exact)
  let .ok index := Zstd.readIndex tight exact | throw (IO.userError "public ZSTD index refused exact limits")
  let some batches := reference input | throw (IO.userError "typed reference expansion")
  check "normalized compression feature, schema and full bases"
    (index.footer.compressedBody && index.footer.fields == input.fields && index.bases == input.bases)
  let .ok (.metadata size) := readEnvelope tight.typed.file.ipc exact 8
    | throw (IO.userError "embedded schema envelope")
  let .ok (feature, fields) := Stream.Mixed.Values.Zstd.Internal.readNormalizedSchema tight.body.schemaNameBytes
      tight.typed.file.ipc (exact.slice 16 size)
    | throw (IO.userError "embedded schema payload")
  check "the original opening schema advertises the same feature and fields"
    (feature && fields == input.fields)
  let start := 16 + size
  check "dictionary and record footer lengths and original ordered extents"
    (index.footer.dictionaries == [⟨start, 216, 40⟩, ⟨start + 256, 232, 72⟩] &&
      index.footer.records == [⟨start + 560, 336, 392⟩, ⟨start + 1288, 336, 16⟩] &&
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

  wantFailure "exact cumulative physical cap" { tight with physicalBytes := 519 }
    (.frame (.record 1) (.limit 1 .physicalBytes 16 15))
  wantFailure "exact cumulative expansion cap" { tight with body.expandedBytes := 581 }
    (.frame (.record 1) (.limit 1 .expandedBytes 4 3))
  wantFailure "exact cumulative wire cap" { tight with typed.file.wireBytes := wire.len - 1 }
    (.frame (.record 1) (.limit 1 .wireBytes 352 351))
  wantFailure "indexed work includes both scans and the expansion" { tight with typed.work := 4249 }
    (.frame (.record 1) (.limit 1 .work 710 709))
  let .error physicalError := Zstd.readIndex { tight with physicalBytes := 519 } exact
    | throw (IO.userError "indexed reader accepted one-under physical bytes")
  let .error expandedError := Zstd.readIndex { tight with body.expandedBytes := 581 } exact
    | throw (IO.userError "indexed reader accepted one-under expanded bytes")
  check "writer and indexed reader charge the same physical and expanded bytes"
    (physicalError == .budget (.record 1) (start + 1288) .physicalBytes 16 15 &&
      expandedError == .budget (.record 1) (start + 1288) .expandedBytes 4 3)
  let .error workError := Zstd.readIndex { tight with typed.work := 4249 } exact
    | throw (IO.userError "indexed reader accepted one-under work")
  check "the indexed writer charges the same work as the reader"
    (workError == .budget (.record 1) (start + 1288) .work 710 709)
  wantFailure "physical dictionary cap spans both bases" { tight with typed.dictionaryBytes := 111 }
    (.frame (.dictionary 1) (.buffer 1 (.limit 2 .bodyBytes 72 71)))
  wantFailure "compressed payload cap spans base and record frames" { tight with body.compressedBytes := 25 }
    (.frame (.record 0) (.buffer 0 (.limit 6 .compressedBytes 13 12)))
  wantFailure "ZSTD block cap spans base and record frames" { tight with body.blocks := 1 }
    (.frame (.record 0) (.buffer 0 (.limit 6 .blocks 1 0)))
  wantFailure "window cap" { tight with body.zstdWindow := 127 }
    (.frame (.dictionary 1) (.buffer 1 (.limit 2 .window 128 127)))
  wantFailure "per-buffer cap" { tight with body.bufferBytes := 140 }
    (.frame (.dictionary 1) (.buffer 1 (.limit 2 .bufferBytes 141 140)))
  wantFailure "name-byte cap accounts for one copy before serializing both" { tight with body.schemaNameBytes := 19 }
    (.schemaNameBytesLimit 20 19)
  wantFailure "codec row cap includes dictionary entries" { tight with body.observation.totalRows := 39 }
    (.frame (.record 0) (.limit 0 .codecRows 32 31))
  wantFailure "codec cell cap includes dictionary entries" { tight with body.observation.totalCells := 135 }
    (.frame (.record 0) (.limit 0 .codecCells 128 127))
  let .ok plain := Values.Writer.emit {} input | throw (IO.userError "uncompressed typed comparison emission")
  let .ok plainIndex := Values.readIndex {} plain | throw (IO.userError "uncompressed typed comparison read")
  check "uncompressed typed file agrees in schema, bases, slots and expanded batches"
    (plainIndex.footer.fields == index.footer.fields && plainIndex.bases == index.bases &&
      plainIndex.observe.batches == index.observe.batches)
  if let some path := directory then
    IO.FS.createDirAll path
    IO.FS.writeBinFile (path / "typed-zstd-file-writer.arrow") exact.toByteArray
  IO.println "Arrow IPC typed ZSTD file writer: exact footer, indexed slots, codec and cumulative limits passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Writer.Tests
