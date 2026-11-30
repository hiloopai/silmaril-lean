module

import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc.Defs
meta import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc.Defs

open Silmaril Silmaril.Formats Silmaril.Relational
open Arrow.RecursiveSchema hiding Limits
open Parquet.RecursiveSchema.Tree.Physical
open Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc

private def take {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError (reprStr cause))

private def load (folder : System.FilePath) (name : String) : IO KBytes := do
  let bytes ← IO.FS.readBinFile (folder / (name ++ ".arrows"))
  return KBytes.ofChunks 1 bytes.size (bytes.data.toList.map UInt8.toNat)

private def measureConversion {α : Type} (label : String) (action : Unit → IO α) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let initial ← IO.getNumHeartbeats
  let result ← action ()
  let allocations := (← IO.getNumHeartbeats) - initial
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{label}: {elapsed / 1000000} ms, {allocations} small allocations"
  return (result, allocations)

private def compare (input : KBytes) (label : String) (totalRows groupCount : Nat) :
    IO (List Binary.Rows.Observation × Nat × Nat) := do
  let limits : Writer.FromIpc.Limits := {}
  let ((direct, completedRows), _) ← measureConversion s!"{label} strict decode + writer" fun _ => do
    let source ← take (Binary.Stream.read limits.ipc input)
    let completedRows := source.batches.map (·.observed)
    let direct ← take (Writer.emit limits.parquet ⟨source.schema, completedRows.map parquetObservation, false⟩)
    return (direct, completedRows)
  unless completedRows.length == groupCount && (completedRows.map (·.rowCount)).sum == totalRows do
    throw (IO.userError s!"wrong source dimensions for {label}")
  let (bridged, admitted) ← measureConversion s!"{label} bridge" fun _ => take (convert limits input)
  unless bridged.bytes = direct.bytes do
    throw (IO.userError s!"wrong Parquet bytes for {label}")
  let (_, refused) ← measureConversion s!"{label} bridge, zero group limit" fun _ => do
    match convert { parquet.tree.maxGroups := 0 } input with
    | .error (.writer (.groupLimit actual)) =>
      unless actual == groupCount do throw (IO.userError s!"wrong group count for {label}")
    | _ => throw (IO.userError s!"expected group limit for {label}")
  return (completedRows, admitted, refused)

private def checkMissingEos (input : KBytes) (completedRows : List Binary.Rows.Observation)
    (selection : Selection) : IO Unit := do
  match convert { parquet.tree.maxGroups := 0 } input false selection with
  | .error (.terminal cause completed) =>
    let wanted : Binary.Stream.Error := .failed completedRows.length input.len (.envelope (.malformed .truncated))
    unless cause = wanted ∧ completed == completedRows do
      throw (IO.userError "wrong source cause or selected prefix at missing EOS")
  | _ => throw (IO.userError "expected missing EOS before group limit")

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected fixture directory")
  let folder := System.FilePath.mk folder
  let (_, smallAdmitted, smallRefused) ← compare (← load folder "rows-1024") "1024 rows" 1024 1
  for rows in [2048, 4096] do
    let _ ← compare (← load folder s!"rows-{rows}") s!"{rows} rows" rows 1
  let (completedRows, largeAdmitted, largeRefused) ← compare (← load folder "rows-8192") "8192 rows" 8192 1
  let truncated ← load folder "large-missing-eos"
  checkMissingEos truncated completedRows Scan.Projection.id
  let empty := completedRows.map fun batch => { batch with rows := batch.rows.map fun _ => [] }
  checkMissingEos truncated empty (fun _ => Scan.Projection.ofArray #[])
  let _ ← compare (← load folder "many-groups") "512 groups" 2 512
  -- Eight times as many rows may use at most sixteen times as many small allocations.
  unless largeAdmitted ≤ 16 * smallAdmitted ∧ largeRefused ≤ 16 * smallRefused do
    throw (IO.userError "superlinear allocation growth in the Binary IPC bridge")
