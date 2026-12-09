module

public import Silmaril.Semantics.MaurerExamples.Bank.Defs

/-! Repeated addition, with distinct or aliased operands. -/

public section

namespace Silmaril.Proofs.Semantics.MaurerExamples

open Silmaril.Semantics.MaurerExamples.Bank
open Silmaril.Semantics.MaurerMachine

private theorem accumulate_succ (x y k : Nat) :
    accumulate x y (k + 1) = .add x y :: accumulate x y k := by
  simp [accumulate, List.replicate_succ]

theorem accumulate_spec (x y k : Nat) (h : x ≠ y) (s : State) :
    let n := (regs s).val y + k * (regs s).val x
    machine.run (accumulate x y k) s = state (n != 0) (write (regs s) y n) ∧
    machine.replies (accumulate x y k) s = List.replicate k (flag s) ++ [n != 0] := by
  induction k generalizing s with
  | zero => simp [accumulate, machine.run_cons, machine.run_nil, Machine.replies]
  | succ k ih =>
    obtain ⟨hr, hb⟩ := ih (machine.step (.add x y) s)
    simp only [accumulate_succ, machine.run_cons, Machine.replies, hr, hb]
    simp [h, List.replicate_succ, Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem accumulate_self_spec (y k : Nat) (s : State) :
    let n := 2 ^ k * (regs s).val y
    machine.run (accumulate y y k) s = state (n != 0) (write (regs s) y n) ∧
    machine.replies (accumulate y y k) s = List.replicate k (flag s) ++ [n != 0] := by
  induction k generalizing s with
  | zero => simp [accumulate, machine.run_cons, machine.run_nil, Machine.replies]
  | succ k ih =>
    obtain ⟨hr, hb⟩ := ih (machine.step (.add y y) s)
    simp only [accumulate_succ, machine.run_cons, Machine.replies, hr, hb]
    simp [List.replicate_succ, Nat.pow_succ, Nat.mul_assoc, Nat.two_mul]

end Silmaril.Proofs.Semantics.MaurerExamples
