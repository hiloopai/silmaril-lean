module

import Silmaril.Dwarf.Info.Defs
import Silmaril.Dwarf.Location.Defs
import Silmaril.Dwarf.Tables.Defs
meta import Silmaril.Dwarf.Info.Defs
meta import Silmaril.Dwarf.Location.Defs
meta import Silmaril.Dwarf.Tables.Defs

/-! Compare each CU low PC in a linked Clang fixture with its symbol address. -/

open Silmaril.Dwarf

private def lowPC (sections : Info.Sections) (u : Info.DebugUnit) : Except String Nat := do
  unless u.header.version == .v5 && u.header.addressSize == 8 do throw "unexpected CU"
  let some ⟨_, 0x17, .unsigned base⟩ := u.root.attribute 0x73 | throw "missing address base"
  let some ⟨_, form, .unsigned i⟩ := u.root.attribute 0x11 | throw "missing low PC"
  unless [0x1b, 0x29, 0x2a, 0x2b, 0x2c].contains form do throw "expected indexed address"
  let off : Wire.Offset := ⟨.addr, base⟩
  let b ← (Tables.locate .little sections .body off u.header.format).mapError reprStr
  let ctx : Location.Context := { version := .v5, size := .double }
  let (loaded, _) ← (Location.readAddresses ctx off b.whole).mapError reprStr
  let some pc := loaded.addr i | throw "address index out of bounds"
  return pc

public def main (args : List String) : IO Unit := do
  let [dir, first, second] := args | throw (IO.userError "expected directory and two decimal PCs")
  let mut sections : Info.Sections := fun _ => none
  for k in [Wire.Section.info, .abbrev, .addr] do
    let bytes ← IO.FS.readBinFile (System.FilePath.mk dir / k.name)
    sections := fun s => if s == k then some bytes else sections s
  let .ok units := Info.decode .standard .little sections 0 .info
    | throw (IO.userError "invalid CU section")
  match units.mapM (lowPC sections) with
  | .error err => throw (IO.userError err)
  | .ok pcs =>
    unless first != second && pcs.map toString == [first, second] do
      throw (IO.userError s!"unexpected CU addresses {pcs}")
    IO.println s!"Address tables agree with symbols at {pcs}"
