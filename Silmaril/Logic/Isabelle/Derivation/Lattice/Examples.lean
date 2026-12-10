module

public import Silmaril.Logic.Isabelle.Derivation.Lattice.Fibers
public import Silmaril.Logic.Isabelle.Institution.Examples

@[expose] public section

/-! # Strictly different derivability with identical standard models -/

namespace Silmaril.Logic.Isabelle.Derivation.Examples

open CategoryTheory HOLLight Institution Isabelle.Pure
open Institution.Metatheory (HolSig)
open Isabelle.Examples (initial truth truthOnly rejecting rejects_truth)

universe u

/-- The free parameter occurs only in the antecedent. -/
def conditional (S : HolSig) : Sentence S :=
  ⟨.imp (.param 0) truth.val, trivial, HasType.truth⟩

def conditionalTruth : Axioms := instances (· = (conditional initial).val)

theorem conditional_included : Included conditionalTruth truthOnly := by
  apply included_of_axioms
  rintro S ⟨_, _⟩ rfl
  exact (mem_closure _ _ _).2 (.impI trivial (.reuse (.extra ⟨truth.val, HasType.truth⟩ (.inl rfl))))

/-- In standard models validity quantifies over all parameter valuations. -/
theorem conditional_models (S : HolSig) :
    (Pure.room.{u} S).modelsOf (conditionalTruth.obj S) = (Pure.room.{u} S).modelsOf (truthOnly.obj S) := by
  apply Set.Subset.antisymm _ (conditional_included.models S)
  rintro M h ⟨_, _⟩ rfl ρ ν π
  exact h (conditional S) rfl ρ ν (fun _ => True) trivial

/-- At one fixed parameter valuation even the rejecting interpretation satisfies the axiom. -/
theorem conditional_at (ρ : TypeValuation.{0}) (ν : FreeEnv rejecting.object ρ) :
    ∀ φ ∈ conditionalTruth.obj initial ∪ ∅, Holds rejecting ρ ν (fun _ => False) BoundEnv.empty φ.val := by
  rintro ⟨p, hp⟩ (rfl | h)
  · exact False.elim
  · exact h.elim

theorem conditional_not_derives : ¬ (logic.{0} conditionalTruth).Derives initial ∅ truth :=
  fun d => rejects_truth fun ρ ν _ =>
    Derives.sound_at d rejecting ρ ν (fun _ => False) (conditional_at ρ ν) BoundEnv.empty (by simp)

theorem conditional_lt : generated conditionalTruth < generated truthOnly :=
  lt_iff_le_not_ge.mpr ⟨included_iff_generated.mp conditional_included, fun h =>
    conditional_not_derives ((included_iff_generated.mpr h).global initial ∅ truth (.extra truth (.inl rfl)))⟩

theorem conditional_incomplete : ¬ (logic.{u} conditionalTruth).Complete :=
  fun hc => conditional_not_derives (hc initial ∅ truth fun M _ =>
    (conditional_models initial ▸ AxiomFamily.models_axioms Pure.inst.{u} initial M) truth rfl)

end Silmaril.Logic.Isabelle.Derivation.Examples
