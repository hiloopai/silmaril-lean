module

public import Silmaril.Computability.MeasuredFamily.Defs

public section

namespace Silmaril.Proofs.Computability.MeasuredFamily

open Silmaril.Computability

variable {Problem Program : Type*} {family : MeasuredFamily Problem Program}
  {cost : HaltCost Program} {f : Nat → Nat}

theorem globalBigO_iff :
    family.GlobalBigO cost f ↔
      family.EventuallyBigO cost f ∧ family.LocallyBounded cost ∧
        (∀ x, family.truth x → f (family.size x) = 0 → cost.FirstHalt (family.program x) 0) := by
  constructor
  · rintro ⟨C, positive, bound⟩
    refine ⟨⟨C, positive, Filter.Eventually.of_forall ?_⟩, ?_, ?_⟩
    · intro n x size truth
      simpa only [size] using bound x truth
    · intro cutoff
      induction cutoff with
      | zero => exact ⟨0, fun _ small => False.elim (Nat.not_lt_zero _ small)⟩
      | succ cutoff ih =>
        obtain ⟨B, localBound⟩ := ih
        refine ⟨max B (C * f cutoff), fun x small truth => ?_⟩
        by_cases previous : family.size x < cutoff
        · obtain ⟨steps, first, within⟩ := localBound x previous truth
          exact ⟨steps, first, within.trans (Nat.le_max_left _ _)⟩
        · have size : family.size x = cutoff :=
            Nat.le_antisymm (Nat.le_of_lt_succ small) (Nat.le_of_not_gt previous)
          obtain ⟨steps, first, within⟩ := bound x truth
          rw [size] at within
          exact ⟨steps, first, within.trans (Nat.le_max_right _ _)⟩
    · intro x truth zero
      obtain ⟨steps, first, within⟩ := bound x truth
      have eq : steps = 0 := Nat.eq_zero_of_le_zero (by simpa only [zero, Nat.mul_zero] using within)
      exact eq ▸ first
  · rintro ⟨⟨C, positive, eventual⟩, localBound, zeroCost⟩
    obtain ⟨cutoff, large⟩ := Filter.eventually_atTop.mp eventual
    obtain ⟨B, small⟩ := localBound cutoff
    refine ⟨max C B, positive.trans_le (Nat.le_max_left _ _), fun x truth => ?_⟩
    by_cases above : cutoff ≤ family.size x
    · obtain ⟨steps, first, within⟩ := large _ above x rfl truth
      exact ⟨steps, first, within.trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))⟩
    · by_cases zero : f (family.size x) = 0
      · exact ⟨0, zeroCost x truth zero, Nat.zero_le _⟩
      · obtain ⟨steps, first, within⟩ := small x (Nat.lt_of_not_ge above) truth
        refine ⟨steps, first, within.trans ((Nat.le_max_right C B).trans ?_)⟩
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (max C B) (Nat.pos_of_ne_zero zero)

variable {Input Code : Type*} {target : MeasuredFamily Input Code} {targetCost : HaltCost Code}

theorem polynomiallyBounded_transport
    (bound : family.PolynomiallyBounded cost) (translate : Input → Problem)
    {A a B b : Nat} (positive : 0 < A)
    (sizeBound : ∀ x, family.size (translate x) + 1 ≤ B * (target.size x + 1) ^ b)
    (truth : ∀ x, target.truth x → family.truth (translate x))
    (stepBound : ∀ x steps, cost.FirstHalt (family.program (translate x)) steps →
      target.truth x → targetCost.HaltsWithin (target.program x) (A * (steps + 1) ^ a)) :
    target.PolynomiallyBounded targetCost := by
  obtain ⟨clock, sourceBound⟩ := bound
  let K := clock.coefficient * B ^ clock.degree
  let degree := b * clock.degree
  refine ⟨⟨A * (K + 1) ^ a, Nat.mul_pos positive (Nat.pow_pos (Nat.succ_pos K)), degree * a⟩, ?_⟩
  intro x hx
  obtain ⟨steps, first, within⟩ := sourceBound (translate x) (truth x hx)
  obtain ⟨targetSteps, targetFirst, targetWithin⟩ := stepBound x steps first hx
  let n := target.size x + 1
  have sourceSteps : steps ≤ K * n ^ degree := calc
    steps ≤ clock.coefficient * (family.size (translate x) + 1) ^ clock.degree := within
    _ ≤ clock.coefficient * (B * n ^ b) ^ clock.degree :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (sizeBound x) _)
    _ = K * n ^ degree := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
  have shifted : steps + 1 ≤ (K + 1) * n ^ degree := calc
    steps + 1 ≤ K * n ^ degree + n ^ degree :=
      Nat.add_le_add sourceSteps (Nat.one_le_pow degree n (Nat.succ_pos _))
    _ = (K + 1) * n ^ degree := by rw [Nat.add_mul, Nat.one_mul]
  refine ⟨targetSteps, targetFirst, targetWithin.trans ?_⟩
  change A * (steps + 1) ^ a ≤ A * (K + 1) ^ a * n ^ (degree * a)
  calc
    A * (steps + 1) ^ a ≤ A * ((K + 1) * n ^ degree) ^ a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left shifted _)
    _ = A * (K + 1) ^ a * n ^ (degree * a) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]

end Silmaril.Proofs.Computability.MeasuredFamily
