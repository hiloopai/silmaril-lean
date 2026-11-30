module

import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Defs
import Silmaril.Formats.Parquet.FlatInt32Writer.RowGroups.Defs

open Silmaril Silmaril.Formats
open Silmaril.Formats.Hive.Manifest.Heterogeneous
open Silmaril.Formats.Parquet

private instance : Inhabited Bytes := ⟨⟨ByteArray.empty⟩⟩

private def schema : Schema :=
  ⟨#[⟨0, "value", .int32 true⟩], ⟨#[⟨"year", .int32 false, .reject⟩]⟩⟩

private def emptyPath := "year=%37/empty.parquet"

private def writerLimits : FlatInt32Writer.Limits := ⟨16, 4096, {}, ⟨{}, 32, ⟨64, 64, ⟨16, 32⟩, 0⟩⟩⟩

private def require {α ε : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError (reprStr cause))

private def schemaOnly : IO Bytes := do
  let footer ← require (FlatInt32Writer.Compact.encodeGroups .unannotated 128
    [⟨"value", true, ⟨0, 0⟩⟩] [])
  return ((Footer.magic.append footer).append (Bytes.ofList (KBytes.unpack 4 footer.length))).append Footer.magic

private def requireEos (trace : Trace schema) : IO Unit :=
  match trace.termination with
  | .eos => pure ()
  | .closed => throw (IO.userError "unexpected close")
  | .readError cause | .closeError cause => throw (IO.userError (reprStr cause))

private def checkEmpty (listing : List String) : IO Unit := do
  let wire ← schemaOnly
  let trace ← require (Discovery.scan schema {} ⟨listing.length, 128⟩ {} (fun path =>
    if path == emptyPath then wire else panic! s!"unexpected byte lookup for {path}") listing)
  requireEos trace
  unless trace.batches.isEmpty do throw (IO.userError "schema-only file emitted a batch")

private def checkMixed (count : Nat) (late : Bool) : IO Unit := do
  let firstPath := "year=1/first.parquet"
  let repeatPath := "year=2/repeat.parquet"
  let boundaryPath := "year=3/boundary.parquet"
  let finalPath := "year=4/final.parquet"
  let listing := ["_SUCCESS", firstPath, repeatPath, repeatPath, "ignored/%GG/notes.txt"] ++
    List.replicate count emptyPath ++ ["_metadata", boundaryPath, finalPath]
  let empty ← schemaOnly
  let first ← require (FlatInt32Writer.RowGroups.assemble writerLimits "value" [[some 11]])
  let repeated ← require (FlatInt32Writer.RowGroups.assemble writerLimits "value" [[], [some 22]])
  let boundary ← require (FlatInt32Writer.RowGroups.assemble writerLimits "value" [[], [some 40], [some 50, none]])
  let final ← require (FlatInt32Writer.RowGroups.assemble writerLimits "value" [[some 99]])
  let bytes path :=
    if path == emptyPath then empty
    else if path == firstPath then first
    else if path == repeatPath then repeated
    else if path == boundaryPath then boundary
    else if !late && path == finalPath then final
    else panic! s!"unexpected byte lookup for {path}"
  let limits : Parquet.FlatProjection.Events.Limits :=
    if late then { primitive.column.column.maxRows := 1 } else {}
  let trace ← require (Discovery.scan schema {} ⟨count + 8, 128⟩ limits bytes listing)
  if late then
    match trace.termination with
    | .readError (.file ordinal path (.readParquet (.groupRowLimit 2 1 2))) =>
      unless ordinal == count + 6 && path == boundaryPath do
        throw (IO.userError s!"wrong failing listing ordinal or path: {ordinal}, {path}")
    | .readError cause | .closeError cause => throw (IO.userError (reprStr cause))
    | .closed | .eos => throw (IO.userError "missing late group failure")
  else
    requireEos trace
  let expectedPrefix : List (Nat × List (Option Int32) × List (Option Int32)) :=
    [(1, [some 11], [some 1]), (0, [], []), (1, [some 22], [some 2]), (0, [], []),
      (1, [some 22], [some 2]), (0, [], []), (1, [some 40], [some 3])]
  let expected := if late then expectedPrefix else expectedPrefix ++ [(2, [some 50, none], [some 3, some 3]),
    (1, [some 99], [some 4])]
  let actual := trace.batches.map fun batch => (batch.rowCount, batch.values (0 : Fin 2),
    batch.values (1 : Fin 2))
  unless actual == expected do throw (IO.userError s!"wrong ordered batches: {repr actual}")
  IO.println s!"{if late then "late" else "success"}: {listing.length} listing entries, {actual.length} batches"

public def main (args : List String) : IO Unit := do
  let [mode, count] := args | throw (IO.userError "expected admit|empty|success|late and repeat count")
  let some count := count.toNat? | throw (IO.userError "invalid repeat count")
  unless (← IO.getEnv "LEAN_ABORT_ON_PANIC") == some "1" do
    throw (IO.userError "set LEAN_ABORT_ON_PANIC=1 to make unexpected lookups fatal")
  match mode with
  | "admit" =>
    let admitted ← require (Discovery.discover schema {} ⟨count, 128⟩ (List.replicate count emptyPath))
    unless admitted.length == count do throw (IO.userError "admission lost occurrences")
    IO.println s!"admit: {count} listing entries, {admitted.length} admitted occurrences"
  | "empty" =>
    checkEmpty (List.replicate count emptyPath)
    IO.println s!"empty: {count} listing entries, EOS with no batches"
  | "success" => checkMixed count false
  | "late" => checkMixed count true
  | _ => throw (IO.userError "expected admit|empty|success|late")
