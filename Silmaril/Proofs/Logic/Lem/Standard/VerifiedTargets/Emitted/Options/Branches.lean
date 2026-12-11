module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Branches.Defs

/-! # The branch equations of Options determine the scheduled operations -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core

namespace Options.Proofs
variable {D : TypeModel} (e : X D ≃ Option Bool) (M : @Model D fragment)

private theorem onOption {p : Option Bool → Prop} :
    (∀ o, p o) ↔ p none ∧ ∀ x, p (some x) :=
  ⟨fun h => ⟨h _, fun x => h _⟩, by rintro ⟨n, s⟩ (_ | x); exact n; exact s x⟩

private theorem map_iff :
    (∀ b ∈ mapBranches, b.Holds M) ↔ (mapStep e (.ofModel M)).holds := by
  simp only [mapBranches, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [mapStep, byConstructor, Equation.byCases]
  rw [onOption]
  exact and_congr Iff.rfl funext_iff

private theorem bind_iff :
    (∀ b ∈ bindBranches, b.Holds M) ↔ (bindStep e (.ofModel M)).holds := by
  simp only [bindBranches, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [bindStep, byConstructor, Equation.byCases]
  rw [onOption]
  exact and_congr Iff.rfl funext_iff

private theorem first_iff :
    (∀ b ∈ caseBranches false, b.Holds M) ↔ (firstStep e (.ofModel M)).holds := by
  simp only [caseBranches, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [firstStep, byConstructor, Equation.byCases]
  rw [onOption]
  exact and_congr Iff.rfl funext_iff

private theorem last_iff :
    (∀ b ∈ caseBranches true, b.Holds M) ↔ (lastStep e (.ofModel M)).holds := by
  simp only [caseBranches, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [lastStep, byConstructor, Equation.byCases]
  rw [onOption]
  exact and_congr Iff.rfl funext_iff

private theorem tags :
    (∀ b ∈ tagBranches, b.Holds M) ↔ (someStep e (.ofModel M)).holds ∧ (noneStep e (.ofModel M)).holds := by
  simp only [tagBranches, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    someStep, noneStep, byConstructor, Equation.byCases, onOption, and_assoc]
  exact and_congr Iff.rfl (and_congr funext_iff (and_congr Iff.rfl funext_iff))

theorem equations_iff (isa : Bool) :
    (∀ b ∈ equations isa, b.Holds M) ↔
      AgreesAt M (model e) (ref .id) ∧ ∀ row ∈ steps e (.ofModel M) isa, row.holds := by
  have hi : identityBranch.Holds M ↔ AgreesAt M (model e) (ref .id) := Iff.rfl
  cases isa <;> simp only [equations, steps, Bool.false_eq_true, ↓reduceIte, List.forall_mem_append,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, map_iff e, bind_iff e,
    first_iff e, last_iff e, tags e, hi] <;> tauto

theorem specifies (isa : Bool) : Branch.Specifies (table isa) (model e) initial (equations isa) where
  covered := Equation.covers_subset (eq := Ground.symbolEq) (by cases isa <;> rfl)
  iff K := by
    rw [equations_iff e]
    refine Iff.trans ?_ (Equation.table_iff (covers e (.ofModel K) isa) (by cases isa <;> rfl) (by cases isa <;> rfl))
    simp only [base, initial, List.forall_mem_cons, AgreesAt]
    tauto

end Options.Proofs
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
