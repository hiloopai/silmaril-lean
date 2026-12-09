module

import Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress.Defs
meta import Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress.Defs

open Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress

public def main (args : List String) : IO Unit := do
  let [source, target] := args
    | throw (IO.userError "usage: EmitCompressed.lean INPUT OUTPUT")
  let input ← IO.FS.readBinFile source
  match emit defaultLimits input with
  | .ok wire => IO.FS.writeBinFile target ⟨wire.toArray⟩
  | .error cause => throw (IO.userError s!"LZ4 run writer refused: {repr cause}")
