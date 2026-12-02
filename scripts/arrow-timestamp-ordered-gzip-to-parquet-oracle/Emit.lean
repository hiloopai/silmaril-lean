module

import Silmaril.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip.Defs
meta import Silmaril.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip.Defs

open Silmaril Silmaril.Formats
open Silmaril.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip

private def load (path : System.FilePath) : IO KBytes := do
  let bytes ← IO.FS.readBinFile path
  return KBytes.ofChunks 1 bytes.size (bytes.data.toList.map UInt8.toNat)

public def main (args : List String) : IO Unit := do
  let folder :: names := args | throw (IO.userError "expected fixture directory and names")
  let directory : System.FilePath := folder
  for name in names do
    let input ← load (directory / (name ++ ".arrow"))
    match convert {} {} input with
    | .ok wire => IO.FS.writeBinFile (directory / (name ++ ".parquet")) wire.data
    | .error cause => throw (IO.userError s!"{name}: {repr cause}")
