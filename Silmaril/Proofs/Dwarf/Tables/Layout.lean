module

public import Silmaril.Dwarf.Tables.Defs

public section
namespace Silmaril.Proofs.Dwarf.Tables
open Silmaril.Dwarf.Tables Silmaril.Dwarf.Wire

private theorem from_iff (a b : Nat) (ts : List Extent) :
    contiguousFrom a b ts = true ↔ Tiling a b ts := by
  constructor
  · induction ts generalizing a with
    | nil => simp only [contiguousFrom, beq_iff_eq]; rintro rfl; exact .empty _
    | cons t ts ih =>
      cases t
      simp only [contiguousFrom, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      rintro ⟨⟨rfl, h⟩, tail⟩
      exact .next h (ih _ tail)
  · intro h
    induction h <;> simp_all [contiguousFrom]

theorem contiguous_iff (size : Nat) (tables : List Extent) :
    contiguous size tables = true ↔ Tiling 0 size tables := by
  exact from_iff ..

private theorem count (a b : Nat) (ts : List Extent) (i : Nat) (h : Tiling a b ts) :
    a ≤ b ∧ (ts.filter (·.contains i)).length = if a ≤ i ∧ i < b then 1 else 0 := by
  induction h with
  | empty => simp
  | next h _ ih =>
    simp only [List.filter_cons, Extent.contains, decide_eq_true_eq] at *
    split <;> simp_all <;> grind

theorem coverage (size : Nat) (tables : List Extent) (h : contiguous size tables = true) (i : Nat) :
    (tables.filter (·.contains i)).length = if i < size then 1 else 0 := by
  simpa using (count 0 size tables i ((contiguous_iff ..).mp h)).2

theorem consistent_iff (unit : Format) (referenced : List Format) :
    consistent unit referenced = true ↔ ∀ f ∈ referenced, f.offsetSize = unit.offsetSize := by
  have eqWidth (f g : Format) : f = g ↔ f.offsetSize = g.offsetSize := by
    cases f <;> cases g <;> decide
  simp [consistent, eqWidth]

end Silmaril.Proofs.Dwarf.Tables
end
