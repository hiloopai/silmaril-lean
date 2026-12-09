module

import Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups.Defs
meta import Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups.Defs

open Silmaril.Formats Silmaril.Formats.Parquet
open Timestamp.Leaf.Delta.Writer.Groups

private def timeUnit : String → IO ColumnarTimestamp.Parquet.TimeUnit
  | "ms" => pure .millis
  | "us" => pure .micros
  | "ns" => pure .nanos
  | _ => throw (IO.userError "expected ms, us or ns")

private def slot (word : String) : IO (Option Int64) := do
  if word = "null" then return none
  let some value := word.toInt? | throw (IO.userError s!"invalid signed tick {word}")
  if value < -(2 ^ 63 : Int) || value ≥ (2 ^ 63 : Int) then throw (IO.userError "tick out of range")
  return some (Int64.ofInt value)

public def main (paths : List String) : IO Unit := do
  for path in paths do
    let unit :: zone :: repetition :: groups := (← IO.FS.readFile path).splitOn "\n"
      | throw (IO.userError s!"invalid writer input {path}")
    unless (zone == "utc" || zone == "local") && (repetition == "optional" || repetition == "required") do
      throw (IO.userError "invalid timestamp flags")
    let input : Input := ⟨"ticks", ⟨← timeUnit unit, zone == "utc"⟩, repetition == "optional",
      ← groups.mapM (fun words => (words.splitOn ",").mapM slot)⟩
    match emit {} input with
    | .ok wire => IO.FS.writeBinFile (path ++ ".parquet") wire.data
    | .error cause => throw (IO.userError s!"emit {path}: {repr cause}")
