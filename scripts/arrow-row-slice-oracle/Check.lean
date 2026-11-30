module

import Silmaril.Formats.Arrow.RowSlice.Ipc
meta import Silmaril.Formats.Arrow.RowSlice.Ipc

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.RowSlice

private def load (path : System.FilePath) : IO KBytes := do
  let bytes ← IO.FS.readBinFile path
  return KBytes.ofChunks 1 bytes.size (bytes.data.toList.map UInt8.toNat)

private def write (path : System.FilePath) (result : Except Error KBytes) : IO Unit :=
  match result with
  | .ok wire => IO.FS.writeBinFile path wire.toByteArray
  | .error cause => throw (IO.userError s!"{path}: {repr cause}")

private def expectError (label : String) (result : Except Error KBytes) (expected : Error) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"{label}: unexpected success")
  | .error cause => unless cause == expected do
      throw (IO.userError s!"{label}: got {repr cause}, expected {repr expected}")

public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture directory")
  let path := System.FilePath.mk root
  let mixed ← load (path / "mixed.arrows")
  let spanning : Window := ⟨1, 5⟩
  let early : Window := ⟨0, 1⟩
  let empty : Window := ⟨2, 0⟩
  write (path / "spanning.lean.arrows") (Ipc.slice {} {} spanning mixed)
  write (path / "boundary.lean.arrows") (Ipc.slice {} {} ⟨2, 2⟩ mixed)
  write (path / "clipped.lean.arrows") (Ipc.slice {} {} ⟨4, 100⟩ mixed)
  write (path / "zero-length.lean.arrows") (Ipc.slice {} { totalRows := 0 } empty mixed)
  write (path / "past-end.lean.arrows") (Ipc.slice {} {} ⟨8, 1⟩ mixed)
  let schemaOnly ← load (path / "schema-only.arrows")
  write (path / "schema-only.lean.arrows") (Ipc.slice {} {} spanning schemaOnly)
  let zeroWidth ← load (path / "zero-width.arrows")
  write (path / "zero-width.lean.arrows") (Ipc.slice {} {} ⟨2, 2⟩ zeroWidth)

  expectError "missing EOS" (Ipc.slice {} {} early (mixed.slice 0 (mixed.len - 8)))
    (.malformed .truncated)
  expectError "trailing bytes" (Ipc.slice {} {} early (mixed ++ KBytes.leaf 1 0))
    (.malformed .trailingBytes)
  let corrupt ← load (path / "late-invalid-utf8.arrows")
  expectError "discarded late UTF-8" (Ipc.slice {} {} early corrupt) (.malformed .invalidUtf8)
  expectError "zero-length sees late UTF-8" (Ipc.slice {} {} empty corrupt) (.malformed .invalidUtf8)
  expectError "input row budget" (Ipc.slice { totalRows := 6 } {} empty mixed) (.limit .totalRows)
  expectError "output row budget" (Ipc.slice {} { totalRows := 4 } spanning mixed) (.limit .totalRows)
  expectError "empty output batches count toward the budget"
    (Ipc.slice {} { ipc := { batches := 3 } } empty mixed) (.limit .batches)
  IO.println "Checked seven Arrow outputs and seven typed refusals."
