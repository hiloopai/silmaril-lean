module

import Silmaril.Logic.Smt.NelsonOppen.Classic.Thms

/-! # Combining disjoint uninterpreted function and predicate symbols -/

namespace Silmaril.Logic.Smt.NelsonOppen.Classic.Examples

open Silmaril.Logic.Institution.Examples
open StableInfinite (QuantifierFree)

private abbrev functions : Language Unit where
  Op _ _ _ := Unit
  Rel _ _ := Empty

private abbrev predicates : Language Unit where
  Op _ _ _ := Empty
  Rel _ _ := Unit

private instance : Countable (StableInfinite.language functions.toFOL).Symbols := by
  change Countable ((Σ n : ℕ, Σ _ : Fin n → Unit, Σ _ : Unit, Unit) ⊕
    (Σ n : ℕ, Σ _ : Fin n → Unit, Empty))
  infer_instance

private instance : Countable (StableInfinite.language predicates.toFOL).Symbols := by
  change Countable ((Σ n : ℕ, Σ _ : Fin n → Unit, Σ _ : Unit, Empty) ⊕
    (Σ n : ℕ, Σ _ : Fin n → Unit, Unit))
  infer_instance

private abbrev ctx : Fin 2 → Unit := fun _ => ()

private def left : List (FOL.Formula functions.toFOL ctx) :=
  [ .eq (.app (n := 1) (w := fun _ => ()) () (fun _ => .var 0)) (.var 1)
  , .not (.eq (.var 0) (.var 1)) ]

private def right : List (FOL.Formula predicates.toFOL ctx) :=
  [ .rel (n := 1) (w := fun _ => ()) () (fun _ => .var 0)
  , .not (.rel (n := 1) (w := fun _ => ()) () (fun _ => .var 1)) ]

private def leftModel : FOL.Structure functions.toFOL where
  carrier _ := Bool
  op _ _ := true
  rel r _ := r.elim

private def rightModel : FOL.Structure predicates.toFOL where
  carrier _ := ℕ
  op o _ := o.elim
  rel _ args := ∀ i, args i = 1

private def leftVal : Fin 2 → Bool := fun i => i == 1
private def rightVal : Fin 2 → ℕ := fun i => if leftVal i then 0 else 1

private theorem leftQf : ∀ φ ∈ left, QuantifierFree φ := by
  simp [left, QuantifierFree]

private theorem rightQf : ∀ φ ∈ right, QuantifierFree φ := by
  simp [right, QuantifierFree]

private theorem leftHolds : ∀ φ ∈ left, φ.Holds leftModel leftVal := by
  simp [left, FOL.Formula.Holds, EQ.Term.eval, leftModel, leftVal]

private theorem rightHolds : ∀ φ ∈ right, φ.Holds rightModel rightVal := by
  simp [right, FOL.Formula.Holds, EQ.Term.eval, rightModel, rightVal, leftVal]

private theorem sameArrangement :
    (Arrangement.ofAssignment (Γ := ctx) (A := fun _ => Bool) leftVal).Realizes
      (A := fun _ => ℕ) rightVal := by
  intro s i j
  cases s
  obtain ⟨i, _⟩ := i
  obtain ⟨j, _⟩ := j
  have h := Arrangement.realizes_ofAssignment (Γ := ctx) (A := fun _ => Bool) leftVal
    () ⟨i, rfl⟩ ⟨j, rfl⟩
  apply h.trans
  change leftVal i = leftVal j ↔ rightVal i = rightVal j
  cases hi : leftVal i <;> cases hj : leftVal j <;> simp [rightVal, hi, hj]

-- The Boolean function model and the natural-number predicate model meet at the
-- arrangement x ≠ y. Use the classic corollary to combine f(x) = y, P(x), and ¬P(y).
theorem disjointUninterpreted :
    ClassicalCombinedSat () ∅ ∅ ctx left right := by
  let _ : Subsingleton functions.toFOL.S := inferInstanceAs (Subsingleton Unit)
  let _ : Subsingleton predicates.toFOL.S := inferInstanceAs (Subsingleton Unit)
  let _ : DecidableEq functions.toFOL.S := inferInstanceAs (DecidableEq Unit)
  let _ : DecidableEq predicates.toFOL.S := inferInstanceAs (DecidableEq Unit)
  let a := Arrangement.ofAssignment (Γ := ctx) (A := fun _ => Bool) leftVal
  apply (classicalCombinedSat_iff_arrangements
    (stablyInfinite_empty (Sg := functions.toFOL) ())
    (stablyInfinite_empty (Sg := predicates.toFOL) ()) leftQf rightQf).2
  refine ⟨a, Arrangement.mem_enumerate a, ?_, ?_⟩
  · refine ⟨leftModel, leftVal,
      (satisfies_nonemptyTheory_iff () ∅ _ leftModel leftVal).2 ⟨⟨false⟩, ?_⟩⟩
    refine ⟨fun _ h => h.elim, fun φ hφ => ?_⟩
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact (Arrangement.holds_formula_iff (M := leftModel) (ρ := leftVal) a).2
        (Arrangement.realizes_ofAssignment (Γ := ctx) (A := fun _ => Bool) leftVal)
    · exact leftHolds φ hφ
  · refine ⟨rightModel, rightVal,
      (satisfies_nonemptyTheory_iff () ∅ _ rightModel rightVal).2 ⟨⟨(0 : ℕ)⟩, ?_⟩⟩
    refine ⟨fun _ h => h.elim, fun φ hφ => ?_⟩
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact (Arrangement.holds_formula_iff (M := rightModel) (ρ := rightVal) a).2 sameArrangement
    · exact rightHolds φ hφ

/--
info: '_private.Silmaril.Logic.Smt.NelsonOppen.Classic.Examples.0.Silmaril.Logic.Smt.NelsonOppen.Classic.Examples.disjointUninterpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms disjointUninterpreted

end Silmaril.Logic.Smt.NelsonOppen.Classic.Examples
