module

import Silmaril.Formats.Zip.Defs
meta import Silmaril.Formats.Zip.Defs

open Silmaril.Formats.Zip

public def main (args : List String) : IO Unit := do
  let [path, count] := args | throw (IO.userError "expected a ZIP path and entry count")
  let some n := count.toNat? | throw (IO.userError "invalid entry count")
  let b ← IO.FS.readBinFile path
  let some a := archive? b | throw (IO.userError s!"rejected {n}-entry fixture")
  unless a.tail.wide.isSome == decide (n > 65535) && a.tail.count == n &&
      a.directory.entries.size == n && a.entries.length == n do
    throw (IO.userError "incorrect entry count or end record")
  IO.println s!"Framed all {n} entries"
