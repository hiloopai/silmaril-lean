module

import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer.Defs
import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.Defs
import Silmaril.Formats.Arrow.StreamWriter.Defs

namespace Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer.Tests

private def require (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"Arrow multi-block LZ4 writer: {label}")

private def accepted {ε α : Type} [Repr ε] (answer : Except ε α) : IO α :=
  match answer with
  | .ok result => pure result
  | .error cause => throw (IO.userError (reprStr cause))

private def refuse (resource : Resource) (limits : Multi.Limits) (sources : List ByteArray) : IO Unit :=
  match emitBody limits sources with
  | .error (.limit kind _ _) => require s!"one-under {repr resource}" (kind == resource)
  | .error cause => throw (IO.userError s!"wrong limit error: {repr cause}")
  | .ok _ => throw (IO.userError s!"one-under {repr resource} unexpectedly accepted")

private def sourceTail : List Char := (List.replicate 512 ['x', 'y']).flatten

private def largeBuffer : ByteArray :=
  ⟨Array.replicate 65536 97 ++ (sourceTail.map (fun c => UInt8.ofNat c.toNat)).toArray⟩

private def checkBody : IO Unit := do
  let noSavings : ByteArray := ⟨(List.range 32 |>.map UInt8.ofNat).toArray⟩
  let sources := [largeBuffer, ByteArray.empty, noSavings, largeBuffer]
  let body ← accepted (emitBody {} sources)
  let charge := body.charge
  let tight : Multi.Limits := {
    body.bodyBytes := 2728
    body.expandedBytes := 133152
    body.compressedBytes := 2660
    body.buffers := 4
    body.bufferBytes := 67890
    quota.blocks := 4
    quota.work := charge.work }
  let exact ← accepted (emitBody tight sources)
  require "aggregate exact charge and padding after two compressed descriptors"
    (charge == ⟨2728, 133152, 2660, 4, charge.work⟩ &&
      body.descriptors == [⟨0, 1338⟩, ⟨1344, 0⟩, ⟨1344, 40⟩, ⟨1384, 1338⟩] &&
      exact.bytes.toList == body.bytes.toList &&
      (body.bytes.slice 1338 6).toList == List.replicate 6 0)
  require "sized prefix, compressed token, stored block word, and literal fallback"
    (body.bytes.readLE 0 8 == some 66560 && body.bytes.readLE 23 4 == some 267 &&
      body.bytes.readLE 27 4 == some 0x0001611f &&
      body.bytes.readLE 298 4 == some (2^31 + 1024) &&
      body.bytes.readLE 1344 8 == some (2^64 - 1))
  let expanded ← accepted (Multi.readBody tight body.bytes.len body.bytes body.descriptors)
  require "ordered decoded buffers and counted blocks"
    (expanded.map (·.bytes.toList) == sources.map (fun source => source.data.toList) &&
      expanded.map (·.blocks) == [2, 0, 0, 2])
  refuse .physical { tight with body.bodyBytes := 2727 } sources
  refuse .expanded { tight with body.expandedBytes := 133151 } sources
  refuse .compressed { tight with body.compressedBytes := 2659 } sources
  refuse .descriptors { tight with body.buffers := 3 } sources
  refuse .blocks { tight with quota.blocks := 3 } sources
  refuse .buffer { tight with body.bufferBytes := 67889 } sources
  refuse .work { tight with quota.work := charge.work - 1 } sources

private def fixtureInput : Arrow.Writer.BatchInput :=
  let text := String.ofList (List.replicate 65536 'a' ++ sourceTail ++ ['雪'])
  ⟨3, [⟨"n", true, .int32 [some (Int32.ofInt (-(2^31))), none, some (Int32.ofInt (2^31 - 1))]⟩,
    ⟨"t", true, .utf8 [some text, none, some ""]⟩,
    ⟨"blank", false, .utf8 [some "", some "", some ""]⟩]⟩

private def checkRecord (directory : Option System.FilePath) : IO Unit := do
  let input := fixtureInput
  let record ← accepted (emitRecord {} {} input)
  let charge := record.body.charge
  let tight : Multi.Limits := {
    body.bodyBytes := charge.physical
    body.expandedBytes := charge.expanded
    body.compressedBytes := charge.compressed
    quota := ⟨charge.blocks, charge.work⟩ }
  let observation : ObservationLimits := { ipc.metadataBytes := record.metadata.len }
  let exact ← accepted (emitRecord tight observation input)
  require "record exact metadata, physical and work caps"
    (exact.metadata.toList == record.metadata.toList && exact.body.bytes.toList == record.body.bytes.toList)
  require "record work includes typed packing and metadata"
    (match emitRecord { tight with quota.work := charge.work - 1 } observation input with
    | .error (.limit .work _ _) => true
    | _ => false)
  require "record metadata one under"
    (match emitRecord tight { observation with ipc.metadataBytes := record.metadata.len - 1 } input with
    | .error (.input (.limit .metadataBytes)) => true
    | _ => false)
  let opening ← accepted (StreamWriter.emitFrame {} ⟨.schema input.fields, 0⟩ KBytes.empty)
  let wire := opening ++ (StreamWriter.envelopeBytes record.metadata.len ++
    (record.metadata ++ (record.body.bytes ++ StreamWriter.eos)))
  let limits : Multi.Stream.Limits := {}
  let initial := Multi.Stream.State.initial limits opening.len
  let some (actual, next) ← accepted (Multi.Stream.readNext limits wire input.fields initial)
    | throw (IO.userError "compressed record is missing")
  require "public stream reader restores the typed columns and physical descriptor order"
    (actual.columns == input.columns.map (fun column => column.values.observe) &&
      actual.metadata.batch.buffers == record.body.descriptors &&
      actual.buffers.map (·.blocks) == [0, 0, 0, 0, 2, 0, 0, 0])
  let terminal ← accepted (Multi.Stream.readNext limits wire input.fields next)
  require "exact EOS" terminal.isNone
  if let some folder := directory then
    IO.FS.createDirAll folder
    IO.FS.writeBinFile (folder / "lz4-multi-record-writer.arrows") wire.toByteArray
  IO.println "Arrow multi-block LZ4 writer: ordered Int32/Utf8, mixed blocks, exact descriptors and cumulative quotas passed"

public def run (directory : Option System.FilePath) : IO Unit := do
  checkBody
  checkRecord directory

end Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer.Tests
