module

import Silmaril.Formats.Compression.Lz4Frame.Multi.Defs
meta import Silmaril.Formats.Compression.Lz4Frame.Multi.Defs

open Silmaril.Formats.Compression.Lz4Frame.Multi

public def main (args : List String) : IO Unit := do
  let [source, target, size, count] := args
    | throw (IO.userError "usage: Interop.lean INPUT OUTPUT DECODED_BYTES BLOCKS")
  let some expected := size.toNat? | throw (IO.userError "invalid decoded size")
  let some blocks := count.toNat? | throw (IO.userError "invalid block count")
  let input ← IO.FS.readBinFile source
  let bounds := ⟨⟨input.size, input.size, expected, expected⟩, blocks, input.size + expected + blocks⟩
  match decode bounds input.data.toList with
  | .ok out => IO.FS.writeBinFile target ⟨out.toArray⟩
  | .error cause => throw (IO.userError s!"LZ4 frame refused: {repr cause}")
