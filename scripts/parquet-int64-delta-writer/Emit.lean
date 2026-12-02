module

import Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer.Defs
import Silmaril.Formats.Parquet.Plain.Defs
meta import Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer.Defs
meta import Silmaril.Formats.Parquet.Plain.Defs

open Silmaril.Formats Silmaril.Formats.Parquet

public def main (paths : List String) : IO Unit := do
  for path in paths do
    let input ← IO.FS.readBinFile path
    let .ok values := Plain.decodeInt64 (input.size / 8) ⟨input⟩
      | throw (IO.userError s!"invalid signed-word input {path}")
    match DeltaBinaryPacked.Writer.encode ⟨4096, 300, 128, 4, 3⟩ values with
    | .ok bytes => IO.FS.writeBinFile (path ++ ".delta") bytes.data
    | .error cause => throw (IO.userError s!"INT64 delta emission for {path}: {repr cause}")
