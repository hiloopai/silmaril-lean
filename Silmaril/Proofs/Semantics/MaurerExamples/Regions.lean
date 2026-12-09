module

public import Silmaril.Semantics.MaurerExamples.Bank.Defs

/-! Exact Maurer regions of addition. Unit vectors witness each dependency. -/

public section

namespace Silmaril.Proofs.Semantics.MaurerExamples

open Silmaril.Semantics.MaurerExamples.Bank

variable (x y : Nat)

private theorem sum_eq (s : State) :
    (exec (.add x y) s).val (some y) = s.val (some y) + s.val (some x) :=
  write_eq (regs s) y _

private def basis (i : Nat) : State := state false (write zero i 1)

private theorem basis_one (i : Nat) : (basis i).val (some i) = 1 := write_eq zero i 1

private theorem basis_off (i : Nat) (m : Option Nat) (h : m ≠ some i) :
    (basis i).val m = (state false zero).val m := by
  cases m with
  | none => rfl
  | some j => exact write_ne zero i 1 j (fun e => h (congrArg some e))

theorem add_outputRegion : computer.outputRegion (exec (.add x y)) = {some y} := by
  ext m
  constructor
  · rintro ⟨s, hs⟩
    cases m with
    | none => exact (hs (flag_value s).symm).elim
    | some i =>
      by_cases h : i = y
      · exact congrArg some h
      · exact (hs (write_ne (regs s) y _ i h)).elim
  · rintro rfl
    refine ⟨basis x, ?_⟩
    rw [sum_eq, basis_one]
    exact Nat.succ_ne_self _

theorem add_inputRegion : computer.inputRegion (exec (.add x y)) = {some x, some y} := by
  ext m
  change _ ↔ m = some x ∨ m = some y
  constructor
  · rintro ⟨s, t, agree, j, hj, hn⟩
    rw [add_outputRegion] at hj
    subst j
    by_contra h
    apply hn
    rw [sum_eq, sum_eq, agree _ (fun e => h (.inr e.symm)), agree _ (fun e => h (.inl e.symm))]
  · have witness (i : Nat) (hi : i = x ∨ i = y) :
        some i ∈ computer.inputRegion (exec (.add x y)) := by
      refine ⟨basis i, state false zero, basis_off i, some y, ?_, ?_⟩
      · rw [add_outputRegion]
        rfl
      · rw [sum_eq, sum_eq]
        change (basis i).val (some y) + (basis i).val (some x) ≠ 0
        rcases hi with rfl | rfl <;> rw [basis_one] <;> omega
    rintro (rfl | rfl)
    · exact witness x (.inl rfl)
    · exact witness y (.inr rfl)

theorem add_reply_support : computer.support (machine.reply (.add x y)) = {none} := by
  ext m
  constructor
  · rintro ⟨s, t, agree, hn⟩
    change m = none
    by_contra h
    apply hn
    simp only [reply, step_add, flag_state]
    exact congrArg (fun n : Nat => n == 1) (agree none (Ne.symm h))
  · rintro rfl
    refine ⟨state false zero, state true zero, ?_, by simp⟩
    rintro (_ | j) hj
    · exact (hj rfl).elim
    · rfl

end Silmaril.Proofs.Semantics.MaurerExamples
