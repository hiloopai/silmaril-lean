module

import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Writer.Defs
meta import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Writer.Defs

open Silmaril
open Silmaril.Formats.Arrow.RecursiveSchema (LogicalKind Schema)
open Silmaril.Formats.Arrow.RecursiveSchema.Stream (Trace Completed readFor)
open Silmaril.Formats.Arrow.RecursiveSchema.Stream.Writer

private def require {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError s!"{repr cause}")

private def expect (wanted : Error) (result : Except Error KBytes) : IO Unit := do
  match result with
  | .error actual =>
    unless actual = wanted do throw (IO.userError s!"expected {repr wanted}, got {repr actual}")
  | .ok _ => throw (IO.userError s!"accepted invalid input expecting {repr wanted}")

private def openFixture (dir : System.FilePath) (name : String) : IO (Trace LogicalKind) := do
  let data ← IO.FS.readBinFile (dir / (name ++ ".arrow"))
  require (readFor LogicalKind {} (KBytes.ofChunks 1 data.size (data.data.toList.map UInt8.toNat)))

private def reemit (dir : System.FilePath) (name : String) : IO Unit := do
  let source ← openFixture dir name
  let batches := source.batches.map Completed.observed
  let wire ← require (emitFor { schema.ipc.batches := batches.length } source.schema batches)
  IO.FS.writeBinFile (dir / (name ++ ".lean.arrow")) wire.toByteArray

private def controls (dir : System.FilePath) : IO Unit := do
  let original ← openFixture dir "mixed"
  let [first, zero] := original.batches.map Completed.observed |
    throw (IO.userError "expected a populated batch followed by a zero-row batch")
  expect (.batchLimit 2 1) (emitFor { schema.ipc.batches := 1 } original.schema [first, zero])
  expect (.batch 1 (.rowCount 1 0)) (emitFor {} original.schema [first, { zero with rowCount := 1 }])
  expect (.batch 0 (.ipc (.limit .bodyBytes))) (emitFor { schema.ipc.bodyBytes := 0 } original.schema [first])
  expect (.batch 0 (.slots 0)) (emitFor { slots := 35 } original.schema [first])

  let schema : Schema LogicalKind := ⟨[.node (some "flag") false .boolean []]⟩
  let good : Observation := ⟨1, [[some (.boolean false)]]⟩
  let missing : Observation := ⟨1, [[none]]⟩
  let wrong : Observation := ⟨1, [[some (.int32 0)]]⟩
  expect (.batch 1 (.required 0 0)) (emitFor {} schema [good, missing, wrong])
  expect (.batch 2 (.booleanKind 0 0)) (emitFor {} schema [good, zero, wrong])
  let invalid : Schema LogicalKind := ⟨[.node none false .boolean schema.fields]⟩
  expect (.schema (.booleanArity 0 1)) (emitFor {} invalid [])

public def main (args : List String) : IO Unit := do
  let folder :: names := args | throw (IO.userError "expected fixture folder and names")
  for name in names do
    reemit folder name
  controls folder
  IO.println "Emitted native mixed recursive streams and checked seven typed refusals"
