module

import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Writer.Defs
import Silmaril.Formats.Arrow.StreamWriter.Defs

namespace Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Writer.Tests

open MetadataWriter.Wire (batchPayload halfwords messagePrefix words)

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def emitBody (limits : Limits) (inputs : List Input) : IO Body :=
  match emit limits inputs with
  | .ok result => pure result
  | .error cause => throw (IO.userError s!"encoding LZ4 buffers: {repr cause}")

private def expectFailure (label : String) (limits : Limits) (inputs : List Input)
    (error : Error) : IO Unit :=
  match emit limits inputs with
  | .ok _ => throw (IO.userError (label ++ " unexpectedly accepted"))
  | .error actual => check s!"{label}: expected {repr error}, got {repr actual}" (actual == error)

private def storedWords : KBytes :=
  Arrow.Writer.emitWords 4 ([2^31, 0, 2^31 - 1] ++ List.range 13)

private def inputs : List Input :=
  [.empty, .run 0 64, .literal (.leaf 2 0xfffd), .stored storedWords]

private def tight : Limits := {
  body.buffers := 4
  body.bodyBytes := 144
  body.expandedBytes := 130
  body.compressedBytes := 105
  body.bufferBytes := 143
  work := 383
}

/-- Test-only compressed RecordBatch metadata. Insert the BodyCompression
reference into the ordinary checked RecordBatch layout. The referenced table
has both enum defaults, LZ4_FRAME and BUFFER. -/
private def lz4Metadata (batch : RecordBatch) (bodyLength : Nat) : KBytes :=
  let payload := batchPayload batch
  let header := words [halfwords 12 24, halfwords 8 16, halfwords 20 4, 0, 16, payload.len - 16]
  messagePrefix 3 64 bodyLength ++ (header ++
    (payload.slice 24 (payload.len - 24) ++ words [halfwords 4 4, 4]))

private def fixture (body : Body) : IO KBytes := do
  let fields : List Field := [⟨"repeated", false, .int32⟩, ⟨"nullable", true, .int32⟩]
  let .ok schema := StreamWriter.emitFrame {} ⟨.schema fields, 0⟩ KBytes.empty
    | throw (IO.userError "test schema emission")
  let batch : RecordBatch := ⟨16, [⟨16, 0⟩, ⟨16, 1⟩], body.descriptors⟩
  let metadata := lz4Metadata batch body.bytes.len
  let .ok decoded := Dictionary.readLz4BatchMessage {} metadata
    | throw (IO.userError "test compression metadata")
  check "exact compressed metadata attributes" (decoded.kind == .record &&
    decoded.metadata == batch && decoded.bodyLength == body.bytes.len)
  return schema ++ (StreamWriter.envelopeBytes metadata.len ++ (metadata ++ (body.bytes ++ StreamWriter.eos)))

public def run (directory : Option System.FilePath) : IO Unit := do
  let body ← emitBody tight inputs
  check "exact aligned descriptors and padding"
    (body.descriptors == [⟨0, 0⟩, ⟨0, 34⟩, ⟨40, 10⟩, ⟨56, 87⟩] && body.bytes.len == 144)
  check "the compressed-length and literal-sentinel prefixes"
    (body.bytes.readLE 0 8 == some 64 && body.bytes.readLE 40 8 == some (2^64 - 1) &&
      body.bytes.readLE 56 8 == some 64)
  check "the compressed run has a distance-one sequence and the stored block has its high bit"
    (body.bytes.readLE 15 4 == some 11 && body.bytes.readLE 19 4 == some 0x0001001f &&
      body.bytes.readLE 71 4 == some (2^31 + 64))
  let .ok expanded := Lz4Frame.readBody tight.body body.bytes.len body.bytes body.descriptors
    | throw (IO.userError "public expander refused the emitted body")
  check "public expander restores every logical buffer"
    (expanded.map (·.bytes.toList) == inputs.map Input.logicalBytes)

  expectFailure "descriptor count" { tight with body.buffers := 3 } inputs (.limit 3 .descriptors 4 3)
  expectFailure "physical bytes" { tight with body.bodyBytes := 143 } inputs (.limit 3 .bodyBytes 144 143)
  expectFailure "expanded bytes" { tight with body.expandedBytes := 129 } inputs
    (.limit 3 .expandedBytes 130 129)
  expectFailure "compressed payload bytes" { tight with body.compressedBytes := 104 } inputs
    (.limit 3 .compressedBytes 105 104)
  expectFailure "per-buffer materialization" { tight with body.bufferBytes := 142 } inputs
    (.limit 3 .bufferBytes 143 142)
  expectFailure "aggregate work" { tight with work := 382 } inputs (.limit 3 .work 383 382)
  expectFailure "empty payload has a dedicated representation" {} [.literal KBytes.empty] (.input 0 .emptyPayload)
  expectFailure "short run" {} [.run 0 12] (.input 0 .runTooShort)
  expectFailure "block maximum" {} [.run 0 65537] (.input 0 .blockSize)
  expectFailure "signed length word" {} [.literal (.leaf (2^63) 0)] (.input 0 .signedWidth)
  expectFailure "malformed source" {} [.stored (.node 3 (.leaf 1 0) (.leaf 1 0))] (.input 0 .source)

  -- Boundaries for both the match nibble and the 255-byte extension.
  for count in [13, 24, 25, 279, 280, 65536] do
    let _ ← emitBody {} [.run 0x5a count]
  let many ← emitBody {} (List.replicate 80 (.literal (.leaf 1 7)))
  check "balanced output supports many descriptors" (many.descriptors.length == 80)
  let empty ← emitBody {} [.empty, .empty]
  check "empty descriptors may share an offset" (empty.descriptors == [⟨0, 0⟩, ⟨0, 0⟩] && empty.bytes.len == 0)
  let stream ← fixture body
  if let some folder := directory then
    IO.FS.createDirAll folder
    IO.FS.writeBinFile (folder / "lz4-buffer-writer.arrows") stream.toByteArray
  IO.println "Arrow IPC LZ4 buffer writer: real match, stored, literal and empty buffers and exact limits passed"

end Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Writer.Tests
