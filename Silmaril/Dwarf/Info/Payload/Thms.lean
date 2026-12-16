module

public import Silmaril.Dwarf.Info.Payload.Defs
import Silmaril.Proofs.Dwarf.Info.Payload.Fields
import Silmaril.Proofs.Dwarf.Info.Payload.Selectors

/-! # Exact form payload and consumption contracts -/

public section
namespace Silmaril.Dwarf.Info.Payload

open Wire (Cursor Endian)

variable {e : Endian} {h : Header} {c rest : Cursor} {v : Value}

/-- Necessary and sufficient byte conditions for the selected layout. -/
theorem payload_iff {l : Layout} :
    Read.payload e l c = .ok (v, rest) ↔ Encodes e l c v rest :=
  Proofs.Dwarf.Info.Payload.payload_iff

/-- Lower-level value reader. Version checking belongs to the attribute reader. -/
theorem value_iff {form : Nat} {ic : Option Int} :
    Read.value e h form ic c = .ok (v, rest) ↔
      ∃ l, layout h form ic = some l ∧ Encodes e l c v rest :=
  Proofs.Dwarf.Info.Payload.value_iff

/-- The remaining-byte fuel does not exclude any complete selector chain. -/
theorem actualForm_iff {declared actual : Nat} :
    Read.actualForm declared c = .ok (actual, rest) ↔ Selectors declared c actual rest :=
  Proofs.Dwarf.Info.Payload.actualForm_iff

theorem readAttribute_iff {s : Spec} {a : Attribute} :
    Read.readAttribute e h s c = .ok (a, rest) ↔ AttributeBytes e h s c a rest :=
  Proofs.Dwarf.Info.Payload.readAttribute_iff

/-- Direct constants consume no DIE bytes, even at the end of a unit. -/
theorem directImplicit (v5 : h.version = .v5) (name : Nat) (n : Int) :
    Read.readAttribute e h ⟨name, 0x21, some n⟩ c = .ok (⟨name, 0x21, .signed n⟩, c) :=
  Proofs.Dwarf.Info.Payload.directImplicit v5 name n c

/-- Repeated selectors must end in 0x21 followed by an actual SLEB128 field. -/
theorem indirectImplicit_iff (v5 : h.version = .v5) (name : Nat) (n : Int) :
    Read.readAttribute e h ⟨name, 0x16, none⟩ c = .ok (⟨name, 0x21, .signed n⟩, rest) ↔
      ∃ mid, Selectors 0x16 c 0x21 mid ∧ Signed mid n rest :=
  Proofs.Dwarf.Info.Payload.indirectImplicit_iff v5 name n

end Silmaril.Dwarf.Info.Payload
