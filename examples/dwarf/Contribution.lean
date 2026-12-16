module

import Silmaril.Dwarf.Wire.Defs
meta import Silmaril.Dwarf.Wire.Defs

/-! Check a single extracted little-endian .debug_info contribution. -/

open Silmaril.Dwarf.Wire

public def main (args : List String) : IO Unit := do
  let [file, expectedVersion, expectedWidth] := args
    | throw (IO.userError "expected section path, version and offset width")
  let bs ← IO.FS.readBinFile file
  let .ok ((fmt, body), rest) := contribution .little (.ofBytes bs)
    | throw (IO.userError "invalid contribution")
  let .ok (version, _) := uint .little 2 body
    | throw (IO.userError "missing version")
  unless rest.remaining == 0 && toString version == expectedVersion &&
      toString fmt.offsetSize == expectedWidth do
    throw (IO.userError "unexpected count, version or offset width")
  IO.println s!"DWARF {version}, {fmt.offsetSize}-byte offsets, {body.remaining} payload bytes"
