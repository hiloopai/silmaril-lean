module

import Silmaril.Formats.Feather.V2.Defs

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader

namespace FeatherV2Regression

private def packed (bytes : ByteArray) : KBytes :=
  .leaf bytes.size (KBytes.leVal bytes.data.toList)

def main : IO Unit := do
  let input ← IO.FS.readBinFile "tests/formats/feather-v2/flat-uncompressed.feather"
  let carrier := packed input
  match readFooterSpan {} carrier with
  | .error error => throw (IO.userError s!"Feather V2 footer rejected: {repr error}")
  | .ok span =>
      IO.println s!"Feather V2 pinned carrier: {carrier.len} bytes, footer at {span.start}"

end FeatherV2Regression

public def main : IO Unit := FeatherV2Regression.main
