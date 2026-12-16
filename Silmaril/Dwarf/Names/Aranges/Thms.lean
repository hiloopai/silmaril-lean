module

public import Silmaril.Dwarf.Names.Aranges.Defs
import Silmaril.Proofs.Dwarf.Names.Aranges.Checks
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

theorem Encodes.aligned (ok : Encodes e c t d) :
    t.header.padding < t.header.stride ∧ (t.header.size + t.header.padding) % t.header.stride = 0 := by
  obtain ⟨_, _, _, _, _, _, _, fields, _⟩ := ok
  exact Header.aligned fields.1

variable {p : Info.Profile} {cat : Info.Catalog} {obj : Nat} {want : Inventory}

theorem check_iff : check p cat obj t want = .ok () ↔ Correct p cat obj t want :=
  Proofs.Dwarf.Names.Aranges.check_iff

theorem readChecked_iff :
    readChecked e c p cat obj want = .ok (t, d) ↔ Encodes e c t d ∧ Correct p cat obj t want :=
  Proofs.Dwarf.Names.Aranges.readChecked_iff

theorem Correct.lookup_iff (ok : Correct p cat obj t want) (seg : Option Nat) (pc : Nat)
    (x : Item) :
    x ∈ t.lookup seg pc ↔ x ∈ want.items ∧ x.Covers want.segmentSize seg pc := by
  obtain ⟨⟨_, _, corr, _⟩, inv⟩ := ok
  simp only [Table.lookup, List.mem_filter, decide_eq_true_eq, corr.2.1, inv x]

theorem checkSection_iff {ws : List Inventory} {ts : List Table} :
    checkSection e p cat obj c ws = .ok ts ↔ Complete e p cat obj c ws ts :=
  Proofs.Dwarf.Names.Aranges.section_iff

theorem Complete.extent {ws : List Inventory} {ts : List Table}
    (ok : Complete e p cat obj c ws ts) :
    ts.length = ws.length ∧ c.pos + (ts.map Table.size).sum = c.limit :=
  Proofs.Dwarf.Names.Aranges.total ok

/-- All candidate owners, with no uniqueness assumption on address coverage. -/
theorem Complete.candidates_iff {ws : List Inventory} {ts : List Table}
    (ok : Complete e p cat obj c ws ts) (id : Info.UnitId) (seg : Option Nat) (pc : Nat) :
    id ∈ candidates obj ts seg pc ↔
      ∃ w ∈ ws, id = w.owner ∧ ∃ x ∈ w.items, x.Covers w.segmentSize seg pc :=
  Proofs.Dwarf.Names.Aranges.candidates_iff ok id seg pc

end Silmaril.Dwarf.Names.Aranges
