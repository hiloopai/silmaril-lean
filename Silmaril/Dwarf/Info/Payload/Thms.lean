module

public import Silmaril.Dwarf.Info.Payload.Defs
import Silmaril.Proofs.Dwarf.Info.Payload.Fields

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

end Silmaril.Dwarf.Info.Payload
