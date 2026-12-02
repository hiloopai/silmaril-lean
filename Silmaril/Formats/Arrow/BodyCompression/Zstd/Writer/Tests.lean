module

import Silmaril.Formats.Arrow.BodyCompression.Zstd.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Defs

namespace Silmaril.Formats.Arrow.BodyCompression.Zstd.Writer.Tests

open MetadataWriter.Wire (fieldBytes zstdBatchBytes)
open Dictionary.Stream.Many.Writer.Internal (schemaFrameWithFeature)

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def emitBody (limits : Limits) (inputs : List Input) : IO Body :=
  match emit limits inputs with
  | .ok result => pure result
  | .error cause => throw (IO.userError s!"encoding ZSTD buffers: {repr cause}")

private def expectFailure (label : String) (limits : Limits) (inputs : List Input)
    (error : Error) : IO Unit :=
  match emit limits inputs with
  | .ok _ => throw (IO.userError (label ++ " unexpectedly accepted"))
  | .error actual => check s!"{label}: expected {repr error}, got {repr actual}" (actual == error)

private def rawWords : KBytes :=
  Arrow.Writer.emitWords 4 ([2^31, 0, 2^31 - 1] ++ List.range 13)

private def inputs : List Input :=
  [.empty, .run 0 64, .literal (.leaf 2 0xfffd), .raw rawWords]

private def tight : Limits := {
  body.observation.ipc := { fields := 2, bodyBytes := 128 }
  body.expandedBytes := 130
  body.compressedBytes := 89
  body.bufferBytes := 140
  body.zstdWindow := 64
  body.blocks := 2
  body.entropyWork := 0
  body.historyWork := 0
  body.commandsPerBlock := 0
  work := 351
}

private def fixture (body : Body) : IO KBytes := do
  let fields : List Field := [⟨"repeated", false, .int32⟩, ⟨"nullable", true, .int32⟩]
  let schema := schemaFrameWithFeature 2 (fields.map fun field => (12, fieldBytes field))
  let batch : RecordBatch := ⟨16, [⟨16, 0⟩, ⟨16, 1⟩], body.descriptors⟩
  let metadata := zstdBatchBytes batch body.bytes.len
  let .ok observed := BodyCompression.readBatch tight.body (schema.slice 8 (schema.len - 8)) metadata body.bytes
    | throw (IO.userError "typed ZSTD batch reader refused the fixture")
  check "exact ZSTD metadata and computed buffer extents"
    (observed.fields == fields && observed.metadata.batch == batch &&
      observed.metadata.bodyLength == body.bytes.len)
  let head := StreamWriter.envelopeBytes metadata.len
  return schema ++ (head ++ (metadata ++ (body.bytes ++ StreamWriter.eos)))

public def run (directory : Option System.FilePath) : IO Unit := do
  let body ← emitBody tight inputs
  check "exact aligned descriptors and padding"
    (body.descriptors == [⟨0, 0⟩, ⟨0, 21⟩, ⟨24, 10⟩, ⟨40, 84⟩] &&
      body.bytes.len == 128 && body.bytes.readLE 21 3 == some 0 &&
      body.bytes.readLE 34 6 == some 0 && body.bytes.readLE 124 4 == some 0)
  check "exact RLE and raw frame block header and literal sentinel"
    (body.bytes.readLE 0 8 == some 64 && body.bytes.readLE 17 3 == some 515 &&
      body.bytes.readLE 24 8 == some (2^64 - 1) &&
      body.bytes.readLE 40 8 == some 64 && body.bytes.readLE 57 3 == some 513)
  let .ok expanded := BodyCompression.readBuffers tight.body body.bytes.len body.bytes body.descriptors
    | throw (IO.userError "public expander refused the emitted body")
  check "public expander restores every logical buffer"
    (expanded.map (·.bytes.toList) == inputs.map Input.logicalBytes)
  check "public expander refuses overlapping descriptors" (match
      BodyCompression.readBuffers tight.body body.bytes.len body.bytes [⟨0, 21⟩, ⟨16, 10⟩] with
    | .error (.body (.malformed .batchLayout)) => true
    | _ => false)

  expectFailure "flat field-derived descriptor cap" { tight with body.observation.ipc.fields := 1 } inputs
    (.limit 3 .descriptors 4 3)
  expectFailure "physical bytes" { tight with body.observation.ipc.bodyBytes := 127 } inputs
    (.limit 3 .bodyBytes 128 127)
  expectFailure "expanded bytes" { tight with body.expandedBytes := 129 } inputs
    (.limit 3 .expandedBytes 130 129)
  expectFailure "compressed frame bytes" { tight with body.compressedBytes := 88 } inputs
    (.limit 3 .compressedBytes 89 88)
  expectFailure "per-buffer materialization" { tight with body.bufferBytes := 139 } inputs
    (.limit 3 .bufferBytes 140 139)
  expectFailure "window" { tight with body.zstdWindow := 63 } inputs (.limit 1 .window 64 63)
  expectFailure "block count" { tight with body.blocks := 1 } inputs (.limit 3 .blocks 2 1)
  expectFailure "aggregate work" { tight with work := 350 } inputs (.limit 3 .work 351 350)
  expectFailure "empty payload has a dedicated representation" {} [.literal KBytes.empty] (.input 0 .emptyPayload)
  expectFailure "empty raw block" {} [.raw KBytes.empty] (.input 0 .emptyPayload)
  expectFailure "short run" {} [.run 0 13] (.input 0 .runTooShort)
  expectFailure "128 KiB block maximum" {} [.run 0 131073] (.input 0 .blockSize)
  expectFailure "signed length word" {} [.literal (.leaf (2^63) 0)] (.input 0 .signedWidth)
  expectFailure "malformed source" {} [.raw (.node 3 (.leaf 1 0) (.leaf 1 0))] (.input 0 .source)

  for count in [14, 255, 256, 65791, 65792, 131072] do
    let _ ← emitBody {} [.run 0x5a count]
  let empty ← emitBody {} [.empty, .empty]
  check "empty descriptors may share an offset" (empty.descriptors == [⟨0, 0⟩, ⟨0, 0⟩] && empty.bytes.len == 0)
  let stream ← fixture body
  if let some folder := directory then
    IO.FS.createDirAll folder
    IO.FS.writeBinFile (folder / "zstd-buffer-writer.arrows") stream.toByteArray
  IO.println "Arrow IPC ZSTD buffer writer: RLE, raw, literal and empty buffers and exact limits passed"

end Silmaril.Formats.Arrow.BodyCompression.Zstd.Writer.Tests
