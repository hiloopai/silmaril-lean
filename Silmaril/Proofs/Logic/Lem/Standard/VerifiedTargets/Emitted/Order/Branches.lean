module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Branches.Defs

/-! # The branch equations of Order determine the scheduled operations -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core

namespace Order.Proofs
open ToIsabelle.Basic.Order
variable {D : TypeModel} (e : X D ≃ carrier.{0}.val) (M : @Model D fragment)

private theorem onOrder {p : ULift.{0} Ordering → Prop} :
    (∀ o, p o) ↔ p (.up .lt) ∧ p (.up .eq) ∧ p (.up .gt) :=
  ⟨fun h => ⟨h _, h _, h _⟩, by rintro ⟨l, m, g⟩ ⟨_ | _ | _⟩ <;> assumption⟩

theorem equations_iff (isa : Bool) :
    (∀ b ∈ equations isa, b.Holds M) ↔ ∀ row ∈ steps e (.ofModel M) isa, row.holds := by
  cases isa <;> simp only [equations, steps, Bool.false_eq_true, ↓reduceIte,
    List.flatMap_cons, List.flatMap_nil, List.forall_mem_append, List.map_cons, List.map_nil,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    casesStep, firstStep, lastStep, byConstructor, Equation.byCases, onOrder] <;> exact and_comm

theorem specifies (isa : Bool) : Branch.Specifies (table isa) (model e) base (equations isa) where
  covered := Equation.covers_subset (eq := Ground.symbolEq) (by cases isa <;> rfl)
  iff K := by
    rw [equations_iff e]
    exact Equation.table_iff (covers e (.ofModel K) isa) (by cases isa <;> rfl) (by cases isa <;> rfl)

end Order.Proofs
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
