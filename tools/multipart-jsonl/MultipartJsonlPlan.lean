module

import Silmaril.Formats.Multipart.Jsonl.Defs
meta import Silmaril.Formats.Multipart.Jsonl.Defs

open Silmaril.Formats.Multipart

/-- Validate one local JSONL file and print its group layout. -/
public def main (args : List String) : IO Unit := do
  let [path, itemLimit, byteLimit] := args
    | throw (IO.userError "usage: FILE MAX_ITEMS MAX_WIRE_BYTES")
  let (some maxItems, some maxWireBytes) := (itemLimit.toNat?, byteLimit.toNat?)
    | throw (IO.userError "limits must be natural numbers")
  let wire := (← IO.FS.readBinFile path).data.toList
  let groups ← match Jsonl.plan ⟨maxItems, maxWireBytes⟩ wire with
    | .ok groups => pure groups
    | .error error => throw (IO.userError s!"group plan rejected: {repr error}")
  if let .error error := Jsonl.parse ⟨0⟩ ⟨0⟩ wire then
    throw (IO.userError s!"record rejected: {repr error}")
  IO.println s!"{Jsonl.formatV1.name}/{Jsonl.formatV1.version} {Jsonl.parserV1.name}/{Jsonl.parserV1.version}"
  IO.println "group firstItem itemCount wireStart wireLength"
  for group in groups do
    IO.println s!"{group.ordinal} {group.firstItem.value} {group.itemCount} {group.wire.start.value} {group.wire.length}"
