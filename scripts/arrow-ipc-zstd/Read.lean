module

import Lean.Data.Json
import Silmaril.Formats.Arrow.BodyCompression.Defs
meta import Lean.Data.Json
meta import Silmaril.Formats.Arrow.BodyCompression.Defs

open Lean Silmaril Silmaril.Formats.Arrow

private def load (path : System.FilePath) : IO KBytes := do
  let raw ← IO.FS.readBinFile path
  return KBytes.ofChunks 1 raw.size (raw.data.toList.map UInt8.toNat)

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
  let [path] := args | return 2
  let directory := System.FilePath.mk path
  for line in ← IO.FS.lines (directory / "cases.tsv") do
    let [name, capText, workCapText] := line.splitOn "\t" | return 2
    let some cap := capText.toNat? | return 2
    let limits : BodyCompression.Limits := { expandedBytes := cap }
    let some workCap := if workCapText == "-" then some limits.historyWork else workCapText.toNat? | return 2
    IO.println (← check directory name { limits with historyWork := workCap }).compress
  return 0
