module

public import Silmaril.Logic.Lem.Indreln.Positive.Seen.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Positive.Seen.Steps

/-! # The union of the finite stages and its successor -/

public section
namespace Silmaril.Logic.Lem.Indreln.Positive.Seen.Proofs
open Core

variable (isa : Bool) (δ : TyEnv 0)

private theorem finite_false (k n : Nat) : row false n ∈ stage isa δ k 0 ↔ n < k := by
  induction k generalizing n with
  | zero => exact iff_of_false id (Nat.not_lt_zero n)
  | succ k ih =>
    cases n with
    | zero => exact iff_of_true (start isa δ _) (Nat.zero_lt_succ k)
    | succ n => exact (next_iff isa δ _ n).trans ((ih n).trans Nat.succ_lt_succ_iff.symm)

private theorem finite_true (k n : Nat) : row true n ∉ stage isa δ k 0 := by
  cases k with
  | zero => exact id
  | succ k =>
    intro h
    have allN := ((limit_iff isa δ (stage isa δ k) n).mp h).2
    exact Nat.lt_irrefl k ((finite_false isa δ k k).mp (allN k))

theorem finite_iff (k : Nat) (b : Bool) (n : Nat) :
    row b n ∈ stage isa δ k 0 ↔ b = false ∧ n < k := by
  cases b with
  | false => simpa using finite_false isa δ k n
  | true => simp only [Bool.true_eq_false, false_and, iff_false]; exact finite_true isa δ k n

theorem omega_iff (b : Bool) (n : Nat) : row b n ∈ atOmega isa δ 0 ↔ b = false := by
  constructor
  · rintro ⟨k, h⟩
    exact ((finite_iff isa δ k b n).mp h).1
  · rintro rfl
    exact ⟨n + 1, (finite_false isa δ _ _).mpr (Nat.lt_succ_self n)⟩

variable (mono : Monotone (step isa δ))

noncomputable abbrev value : Relations (world isa).types sig δ :=
  letI := (world isa).types
  denotes (runtime isa) δ (group isa).clauses mono

private theorem fixed : step isa δ (value isa δ mono) = value isa δ mono :=
  Positive.unfold (runtime isa) δ (group isa).clauses mono

private theorem all_false (n : Nat) : row false n ∈ value isa δ mono 0 := by
  induction n with
  | zero => rw [← fixed]; exact start isa δ _
  | succ n ih => rw [← fixed]; exact (next_iff isa δ _ n).mpr ih

theorem least_iff (b : Bool) (n : Nat) :
    row b n ∈ value isa δ mono 0 ↔ b = false ∨ n = 0 := by
  cases b with
  | false => exact iff_of_true (all_false isa δ mono n) (.inl rfl)
  | true =>
    rw [← fixed, limit_iff]
    simp [all_false]

theorem successor : step isa δ (atOmega isa δ) = value isa δ mono := by
  rw [← fixed]
  funext i
  have e := Fin.eq_zero i
  subst i
  ext xs
  rw [steps, steps]
  simp only [omega_iff, all_false]

end Silmaril.Logic.Lem.Indreln.Positive.Seen.Proofs
