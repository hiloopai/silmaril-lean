module

public import Silmaril.Semantics.MaurerWP.Examples.Defs
public import Silmaril.Semantics.MaurerWP.Footprint.Thms
import Silmaril.Proofs.Semantics.MaurerWP.Examples

public section

namespace Silmaril.Semantics.MaurerWP.Examples

theorem counter_satisfies : Satisfies counter twice := by
  intro i
  cases i <;> exact ⟨_, rfl, rfl⟩

theorem smallCounter_eq : smallCounter = least counter twice :=
  finiteLeast_eq counter twice [false, true] (by intro b; cases b <;> simp)

theorem smallCounter_step (a : Op) (x : Nat) :
    smallCounter a x = if a = .inc ∧ x < 3 then some (x + 1) else none :=
  Proofs.smallCounter_step a x

/-- The executable model with just three transitions is genuinely least. -/
theorem smallCounter_least :
    Submodel smallCounter counter ∧ Satisfies smallCounter twice ∧
      ∀ n, Submodel n counter → Satisfies n twice → Submodel smallCounter n := by
  rw [smallCounter_eq]
  exact least_sufficient counter_satisfies

/-- The least whole-instruction mask still enables increment at three. -/
theorem mask_strictly_larger :
    Submodel smallCounter (mask counter (used twice)) ∧
      ¬ Submodel (mask counter (used twice)) smallCounter := by
  refine ⟨smallCounter_eq.symm ▸ least_below_mask counter_satisfies, fun h => ?_⟩
  have e := h .inc 3 4 ((restrict_step ..).mpr ⟨⟨false, by simp [twice]⟩, rfl⟩)
  simp [smallCounter_step] at e

/-- From two, the second increment is UB. Even the trivial postcondition fails. -/
theorem insufficient_start : ¬ wp smallCounter [.inc, .inc] (fun _ => True) 2 :=
  not_wp_of_undefined (by decide)

theorem stay_satisfies : Satisfies stay roundTrip := fun _ => ⟨false, rfl, rfl⟩

theorem flip_satisfies : Satisfies flip roundTrip := fun _ => ⟨false, rfl, rfl⟩

/-- Without a common reference, the first step would have to choose both bits. -/
theorem no_least_roundTrip :
    ¬ ∃ m, Satisfies m roundTrip ∧ ∀ n, Satisfies n roundTrip → Submodel m n :=
  Proofs.no_least_roundTrip

end Silmaril.Semantics.MaurerWP.Examples
