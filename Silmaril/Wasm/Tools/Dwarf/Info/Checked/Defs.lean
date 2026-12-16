module

public import Silmaril.Wasm.Tools.Dwarf.Info.Defs
public import Silmaril.Dwarf.Info.Defs

/-! # Checked view of the existing Wasm addr2line section bundle -/

@[expose] public section
namespace Silmaril.Wasm.Tools.Dwarf

/-- The legacy bundle cannot distinguish empty sections from absent sections.
Treat both conservatively as absent. -/
def Secs.checkedSections (s : Secs) : Silmaril.Dwarf.Info.Sections := fun key =>
  let bytes := match key with
    | .info => s.info
    | .abbrev => s.abbr
    | .line => s.line
    | .str => s.str
    | .lineStr => s.lineStr
    | .strOffsets => s.strOffsets
    | .addr => s.addr
    | .ranges => s.ranges
    | .rnglists => s.rnglists
    | .aranges => s.aranges
    | _ => ByteArray.empty
  if bytes.isEmpty then none else some bytes

def Secs.checkedUnits (s : Secs) (obj : Nat) :
    Except Silmaril.Dwarf.Info.Error (List Silmaril.Dwarf.Info.DebugUnit) :=
  Silmaril.Dwarf.Info.decode .standard .little s.checkedSections obj .info

end Silmaril.Wasm.Tools.Dwarf
