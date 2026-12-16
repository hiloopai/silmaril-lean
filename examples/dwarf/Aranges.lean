module

import Silmaril.Dwarf.Names.Aranges.Defs
import Silmaril.Dwarf.Info.Traversal.Defs
meta import Silmaril.Dwarf.Names.Aranges.Defs
meta import Silmaril.Dwarf.Info.Traversal.Defs

/-! Check linked .debug_aranges against expected CU starts and symbol extents. -/

open Silmaril.Dwarf Silmaril.Dwarf.Names.Aranges

private def inventories : List Nat → Option (List Inventory)
  | [] => some []
  | owner :: a :: n :: b :: k :: rest => do
    let tails ← inventories rest
    return ⟨⟨0, .info, owner⟩, 0, [⟨0, a, n⟩, ⟨0, b, k⟩]⟩ :: tails
  | _ => none

private def inspect (info abbr data : ByteArray) (ws : List Inventory)
    (fmt : Wire.Format) : Except String Unit := do
  let sections : Info.Sections := fun
    | .info => some info
    | .abbrev => some abbr
    | _ => none
  let idx ← (Info.Traversal.decode .gnuFlags .little sections 0 .info).mapError reprStr
  unless idx.units.length == 2 && ws.length == 2 do throw "expected two CUs"
  let cat : Info.Catalog := { units := idx.units }
  let ts ← (checkSection .little .gnuFlags cat 0 (.ofBytes data) ws).mapError reprStr
  for (t, want) in ts.zip ws do
    unless t.header.format == fmt do throw "unexpected aranges format"
    for x in want.items do
      unless want.owner ∈ candidates 0 ts none x.start do throw "missing CU candidate"
      unless x ∈ t.lookup none x.start && x ∉ t.lookup none (x.start + x.size) do
        throw "bad lookup at symbol boundary"

public def main (args : List String) : IO Unit := do
  let dir :: width :: fields := args | throw (IO.userError "expected path, format and ranges")
  let some ws := (fields.mapM String.toNat?).bind inventories
    | throw (IO.userError "expected decimal offsets and lengths")
  let path := System.FilePath.mk dir
  let info ← IO.FS.readBinFile (path / "info")
  let abbr ← IO.FS.readBinFile (path / "abbrev")
  let data ← IO.FS.readBinFile (path / "aranges")
  let fmt ← match width with
    | "32" => pure Wire.Format.dwarf32
    | "64" => pure Wire.Format.dwarf64
    | _ => throw (IO.userError "expected 32 or 64")
  match inspect info abbr data ws fmt with
  | .ok () => pure ()
  | .error err => throw (IO.userError err)
