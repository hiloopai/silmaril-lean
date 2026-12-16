module

public import Silmaril.Wasm.Tools.Dwarf.Line.Defs
public import Silmaril.Dwarf.Line.Defs

/-! # Use the checked line machine with Wasm section inputs -/

@[expose] public section

namespace Silmaril.Wasm.Tools.Dwarf

open Silmaril.Dwarf

/-- Adapt little-endian Wasm sections without changing the addr2line consumer.
Indexed split strings remain unsupported by the checked reader. -/
def StrSecs.lineContext (s : StrSecs) (debugLine : ByteArray) (addressSize : Nat)
    (compDir : Line.Path) : Line.Context where
  endian := .little
  v4AddressSize := addressSize
  v4CompDir := compDir
  sections
    | .line => some debugLine
    | .str => some s.debugStr
    | .lineStr => some s.debugLineStr
    | _ => none

/-- Project only the four registers of a legacy Wasm row. This forgets op_index,
point flags, file identity, ISA and discriminator. -/
def LRow.ofChecked (r : Line.Row) : LRow :=
  ⟨r.regs.pc.address, r.regs.file, r.regs.line, r.regs.column⟩

end Silmaril.Wasm.Tools.Dwarf
