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

theorem section_iff {e : Wire.Endian} {c : Wire.Cursor} {ws : List Inventory} {ts : List Table} :
    checkSection e p cat obj c ws = .ok ts ↔ Complete e p cat obj c ws ts := by
  constructor
  · intro ok
    induction ws generalizing ts c with
    | nil =>
      unfold checkSection at ok
      split at ok
      next eq => cases Except.ok.inj ok; exact .done eq
      next => cases ok
    | cons want ws ih =>
      unfold checkSection at ok
      split at ok
      next => cases ok
      next t d hr =>
        cases rest : checkSection e p cat obj d ws with
        | error => rw [rest] at ok; cases ok
        | ok xs =>
          rw [rest] at ok
          cases Except.ok.inj ok
          obtain ⟨enc, link⟩ := readChecked_iff.mp hr
          exact .next enc link (ih rest)
  · intro h
    induction h with
    | done eq => simp [checkSection, eq]
    | next enc link _ ih => simp [checkSection, readChecked_iff.mpr ⟨enc, link⟩, ih, Except.map]

theorem candidates_iff {e : Wire.Endian} {c : Wire.Cursor} {ws : List Inventory} {ts : List Table}
    (ok : Complete e p cat obj c ws ts) (id : Info.UnitId) (seg : Option Nat) (pc : Nat) :
    id ∈ candidates obj ts seg pc ↔
      ∃ w ∈ ws, id = w.owner ∧ ∃ x ∈ w.items, x.Covers w.segmentSize seg pc := by
  induction ok with
  | done => simp [candidates]
  | @next c d t want ws ts _ corr _ ih =>
    obtain ⟨⟨_, _, owner, _⟩, inv⟩ := corr
    unfold Silmaril.Dwarf.Names.Agrees at inv
    have hits : (t.lookup seg pc).isEmpty = false ↔
        ∃ x ∈ want.items, x.Covers want.segmentSize seg pc := by
      simp [Table.lookup, owner.2.1, inv]
    unfold candidates at *
    cases he : (t.lookup seg pc).isEmpty <;>
      simp [he, ← owner.1, ← hits, ih]

end Silmaril.Proofs.Dwarf.Names.Aranges
