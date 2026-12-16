module

public import Silmaril.Dwarf.Frame.Grammar.Defs
import Silmaril.Proofs.Dwarf.Frame.Grammar

/-! # Exact decoding and progress for the operand grammar -/

public section
namespace Silmaril.Dwarf.Frame.Grammar

theorem Pattern.read_iff {α ε : Type} (err : Nat → Wire.Error → ε) (e : Wire.Endian)
    (p : Pattern α) (c : Wire.Cursor) (v : α) (rest : Wire.Cursor) :
    p.read err e c = .ok (v, rest) ↔ p.Matches e c v rest :=
  Silmaril.Proofs.Dwarf.Frame.Grammar.pattern_ok err e p c v rest

/-- At least the opcode byte is consumed. The input and end boundary are unchanged. -/
theorem Encodes.advanced {e : Wire.Endian} {w : Width} {f : Int}
    {c rest : Wire.Cursor} {op : Instr} (h : Encodes e w f c op rest) :
    ∃ n, Wire.Advanced c rest (1 + n) :=
  Silmaril.Proofs.Dwarf.Frame.Grammar.encodes_span h

end Silmaril.Dwarf.Frame.Grammar
