module

public import Silmaril.Dwarf.Names.Aranges.Defs
import Silmaril.Dwarf.Info.Thms
import Silmaril.Proofs.Dwarf.Names.Lookup
import Silmaril.Proofs.Dwarf.Names.Aranges.Grammar

/-! # Exact linkage and lookup relative to a supplied address inventory -/

public section
namespace Silmaril.Proofs.Dwarf.Names.Aranges
open Silmaril.Dwarf Silmaril.Dwarf.Names.Aranges

variable {p : Info.Profile} {cat : Info.Catalog} {obj : Nat} {t : Table} {want : Inventory}

theorem check_iff : check p cat obj t want = .ok () ↔ Correct p cat obj t want := by
  unfold check
  constructor
  · intro h
    split at h
    next => cases h
    next u selected =>
      split at h
      next valid =>
        exact ⟨⟨u, (Info.select_iff ..).mp selected, valid.1, Info.check_iff.mp valid.2.1⟩,
          (validate_iff ..).mp valid.2.2⟩
      next => cases h
  · rintro ⟨⟨u, selected, corr, unit⟩, inv⟩
    rw [(Info.select_iff ..).mpr selected]
    dsimp only
    rw [ite_eq_left ⟨corr, Info.check_iff.mpr unit, (validate_iff ..).mpr inv⟩]

theorem readChecked_iff {e : Wire.Endian} {c d : Wire.Cursor} :
    readChecked e c p cat obj want = .ok (t, d) ↔ Encodes e c t d ∧ Correct p cat obj t want := by
  rw [← read_iff, ← check_iff]
  unfold readChecked
  constructor
  · intro ok
    split at ok
    next => cases ok
    next tab rest hr =>
      split at ok
      next => cases ok
      next hc =>
        cases Except.ok.inj ok
        exact ⟨hr, hc⟩
  · rintro ⟨hr, hc⟩
    rw [hr]
    dsimp only
    rw [hc]

end Silmaril.Proofs.Dwarf.Names.Aranges
