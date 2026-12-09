module

import Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Defs
meta import Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Defs

open Silmaril.Formats.Compression.Lz4Frame.Multi.Writer

public def main (args : List String) : IO Unit := do
  let [source, target] := args
    | throw (IO.userError "usage: Emit.lean INPUT OUTPUT")
  let input ← IO.FS.readBinFile source
  let limits : Limits := ⟨frameSize input.size, input.size, blockCount input.size, work input.size⟩
  match emit limits input with
  | .ok wire => IO.FS.writeBinFile target ⟨wire.toArray⟩
  | .error cause => throw (IO.userError s!"LZ4 stored writer refused: {repr cause}")
