module

public import Silmaril.Dwarf.Names.Aranges.Defs
import Silmaril.Proofs.Dwarf.Names.Aranges.Grammar
import Silmaril.Proofs.Dwarf.Names.Aranges.Size

/-! # DWARF 4/5 .debug_aranges contracts -/

public section
namespace Silmaril.Dwarf.Names.Aranges
open Wire

theorem read_iff (e : Endian) (c : Cursor) (t : Table) (rest : Cursor) :
    (read e).run c = .ok (t, rest) ↔ Encodes e c t rest :=
  Proofs.Dwarf.Names.Aranges.read_iff e c t rest

variable {e : Endian} {h : Header} {c d : Cursor} {t : Table}

theorem Header.aligned (pos : 0 < h.addressSize) :
    h.padding < h.stride ∧ (h.size + h.padding) % h.stride = 0 :=
  Proofs.Dwarf.Names.Aranges.aligned pos

theorem Encodes.extent (ok : Encodes e c t d) :
    Advanced c d t.size ∧ c.pos < d.pos ∧ d.pos ≤ c.limit :=
  Proofs.Dwarf.Names.Aranges.extent ok

theorem Encodes.items (ok : Encodes e c t d) (x : Item) (hx : x ∈ t.items) :
    x.Valid t.header ∧ x.segment < 256 ^ t.header.segmentSize ∧
      x.size < 256 ^ t.header.addressSize := by
  obtain ⟨_, _, _, _, _, _, _, _, run, _⟩ := ok
  exact Proofs.Dwarf.Names.Aranges.valid_items run x hx

theorem Encodes.unique {s : Table} {rest : Cursor} (ht : Encodes e c t d)
    (hs : Encodes e c s rest) : (t, d) = (s, rest) :=
  Except.ok.inj (((read_iff ..).mpr ht).symm.trans ((read_iff ..).mpr hs))

end Silmaril.Dwarf.Names.Aranges
