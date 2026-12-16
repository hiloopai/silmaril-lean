module

public import Silmaril.Dwarf.Names.Defs

public section
namespace Silmaril.Proofs.Dwarf.Names
open Silmaril.Dwarf.Names Silmaril.Dwarf.Wire

theorem validate_iff {α : Type} [DecidableEq α] (actual expected : List α) :
    validate actual expected = true ↔ Agrees actual expected := by
  simp only [validate, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Agrees]
  exact ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩

theorem name_correct (actual expected : List Symbol) (ok : validate actual expected = true)
    (name : List UInt8) (s : Symbol) :
    s ∈ lookupName actual name ↔ s ∈ expected ∧ s.name = name := by
  have h := (validate_iff actual expected).mp ok
  simp [lookupName, h s]

theorem address_correct (actual expected : List Range) (ok : validate actual expected = true)
    (pc unit : Nat) :
    unit ∈ lookupAddress actual pc ↔
      ∃ r ∈ expected, r.unit = unit ∧ r.start ≤ pc ∧ pc < r.start + r.size := by
  have h := (validate_iff actual expected).mp ok
  unfold Agrees at h
  simp only [lookupAddress, List.mem_map, List.mem_filter, decide_eq_true_eq, h]
  simp [Range.contains, and_comm, and_assoc]

theorem verified_iff {α : Type} [DecidableEq α] (parser : Parser (List α)) (c rest : Cursor)
    (actual expected : List α) :
    verified parser c expected = .ok (some (actual, rest)) ↔
      parser.run c = .ok (actual, rest) ∧ Agrees actual expected := by
  rw [← validate_iff]
  unfold verified
  cases parser.run c with
  | error _ => simp [Except.map]
  | ok pair =>
    obtain ⟨xs, tail⟩ := pair
    simp only [Except.map, Except.ok.injEq]
    split <;> simp_all <;> grind

end Silmaril.Proofs.Dwarf.Names
end
