module

public import Silmaril.SSA.Refinement.Context.Cut.Defs
import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms

/-! An exact lower bound on the cut needed to observe a waiting thread. -/

public section

namespace SSA.Refinement.Context.Proofs

open Pool Machine.DetCounter Observations.Examples Countdown

private theorem at_zero (f : ℕ → Program) :
    (Countdown.body 0).bind (Sum.elim Tree.ret f) = wait ⊥ := by
  rw [Countdown.body, Tree.bind_node]
  simp only [Tree.bot_bind, wait]

private theorem restart (f : ℕ → Program) (n : ℕ) :
    (Countdown.body (n + 1)).bind (Sum.elim Tree.ret f) = f n := by
  rw [Countdown.body, Tree.ret_bind]
  rfl

theorem countdown (n : ℕ) : Tree.dagger Countdown.body n = wait ⊥ := by
  induction n with
  | zero => rw [Tree.dagger_fix, at_zero]
  | succ n ih => rw [Tree.dagger_fix, restart, ih]

private theorem not_stuck_bot : ¬ stuck ⊥ := by
  rintro ⟨_, _, run, _, hd⟩
  exact hd.1 ⟨0, owned, reach_keeps_bot run (FMap.val_single_self ..)⟩

theorem countdown_cut (m n : ℕ) : stuck (Tree.cutOff Countdown.body (fun _ => ⊥) m n) ↔ n < m := by
  induction m generalizing n with
  | zero =>
    rw [Tree.cutOff, Tree.rounds, Tree.ret_bind]
    exact iff_of_false not_stuck_bot (Nat.not_lt_zero n)
  | succ m ih =>
    rw [Tree.cutOff_succ]
    cases n with
    | zero =>
      rw [at_zero]
      exact iff_of_true wait_dead.2.2 (Nat.zero_lt_succ _)
    | succ n => rw [restart, ih, Nat.succ_lt_succ_iff]

end SSA.Refinement.Context.Proofs
