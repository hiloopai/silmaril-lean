module

import Lean.Data.Json
import Silmaril.Formats.Arrow.BodyCompression.Defs
meta import Lean.Data.Json
meta import Silmaril.Formats.Arrow.BodyCompression.Defs

open Lean Silmaril Silmaril.Formats.Arrow

private def load (path : System.FilePath) : IO KBytes := do
  let raw ← IO.FS.readBinFile path
  let chunkSize := 256
  let mut chunks := []
  for start in [0:raw.size:chunkSize] do
    let count := min chunkSize (raw.size - start)
    let value := KBytes.leVal ((List.range' start count).map fun i => raw[i]!)
    chunks := value :: chunks
  return KBytes.ofChunks chunkSize raw.size chunks.reverse

private def fieldJson (field : Field) : Json :=
  .arr #[toJson field.name, toJson field.nullable,
    toJson (match field.type with | .int32 => "int32" | .utf8 => "utf8")]

private def cellJson : Option Value → Json
  | none => .null
  | some (.int32 value) => toJson value.toInt
  | some (.utf8 value) => toJson value

private def bufferJson (buffer : BodyCompression.ExpandedBuffer) : Json :=
  let wire := buffer.plan.wire
  let encoding := match buffer.plan.encoding with
    | .empty => .arr #[toJson "empty"]
    | .literal => .arr #[toJson "literal"]
    | .zstd declared => .arr #[toJson "zstd", toJson declared]
  .arr #[toJson wire.offset, toJson wire.length, encoding, toJson (buffer.bytes.toList.map UInt8.toNat)]

private def observationJson (batch : BodyCompression.Observed) : Json :=
  Json.mkObj [
    ("fields", toJson (batch.fields.map fieldJson)),
    ("rows", toJson batch.metadata.batch.rowCount),
    ("bodyLength", toJson batch.metadata.bodyLength),
    ("nodes", toJson (batch.metadata.batch.nodes.map fun n => (n.length, n.nullCount))),
    ("buffers", toJson (batch.buffers.map bufferJson)),
    ("columns", toJson (batch.columns.map (·.map cellJson)))]

private def describe {α ε : Type} [Repr ε] : Except ε α → Json
  | .ok _ => toJson "ok"
  | .error error => toJson (reprStr error)

private def check (directory : System.FilePath) (name : String) (limits : BodyCompression.Limits) : IO Json := do
  let schema ← load (directory / (name ++ ".schema"))
  let record ← load (directory / (name ++ ".record"))
  let body ← load (directory / (name ++ ".body"))
  let outcome := match BodyCompression.readBatch limits schema record body with
    | .ok batch => observationJson batch
    | .error error => toJson (reprStr error)
  let mixed := do
    let fields ← (MixedFlat.readSchema {} schema).mapError MixedFlat.MetadataError.metadata
    MixedFlat.readMetadata {} 4096 4096 fields record
  return Json.mkObj [("case", toJson name), ("outcome", outcome),
    ("primitiveSchema", describe (readMessage {} schema)),
    ("primitiveRecord", describe (readMessage {} record)), ("mixed", describe mixed)]

public def main (args : List String) : IO UInt32 := do
  if let ["--resource", path, name, mode, historyCap] := args then
    let directory := System.FilePath.mk path
    let some historyWork := historyCap.toNat? | return 2
    let body ← load (directory / (name ++ ".body"))
    if mode == "load" then
      IO.println body.len
      return 0
    if mode != "read" then return 2
    let schema ← load (directory / (name ++ ".schema"))
    let record ← load (directory / (name ++ ".record"))
    match BodyCompression.readBatch { historyWork := historyWork } schema record body with
    | .ok _ => IO.println "ok"
    | .error error => IO.println (reprStr error)
    return 0
  let [path] := args | return 2
  let directory := System.FilePath.mk path
  for line in ← IO.FS.lines (directory / "cases.tsv") do
    let [name, capText, workText, blockText, nameText] := line.splitOn "\t" | return 2
    let defaults : BodyCompression.Limits := {}
    let readCap := fun text fallback => if text == "-" then some fallback else text.toNat?
    let some expandedBytes := readCap capText defaults.expandedBytes | return 2
    let some historyWork := readCap workText defaults.historyWork | return 2
    let some blocks := readCap blockText defaults.blocks | return 2
    let some schemaNameBytes := readCap nameText defaults.schemaNameBytes | return 2
    IO.println (← check directory name { expandedBytes, historyWork, blocks, schemaNameBytes }).compress
  return 0
