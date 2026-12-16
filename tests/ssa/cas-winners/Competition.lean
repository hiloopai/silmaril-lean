module

import Silmaril.SSA.CASWinners.Competition.Thms

/-! Boundary cases on the actual SSA machine. -/

open SSA RAV CASOutcomes CASWinners

-- Writing 0 back consumes a timestamp and lets a second comparison with 0 write too.
example (l : ℕ) (m : Mem ℕ) (V : RA.View ℕ) (seen : V.ts l = 1) :
    ∃ U n W p, Step l (.num 0) (.num 0) V (wr m l 1 Nat.zero_lt_one (.num 0) V) (.inr .unit) U n ∧
      Step l (.num 0) (.num 2) V n (.inr .unit) W p := by
  have e := FMap.val_insert_self m l ⟨Hist.one 1 Nat.zero_lt_one (.num 0, V.set l 1)⟩
  exact (both_write_iff e (Hist.chain_one 1 Nat.zero_lt_one _) (by simp [seen]) (by simp [seen])).2
    ⟨Hist.lastVal_one .., rfl⟩

-- The last value is back to 0. Two different children, both at the
-- original view, can both miss. A success was also possible.
example (l : ℕ) : ∃ m V U W n,
    Step l (.num 0) (.num 1) V m (.inl (.num 1)) U m ∧
    Step l (.num 0) (.num 2) V m (.inl (.num 1)) U m ∧
    Step l (.num 0) (.num 1) V m (.inr .unit) W n := by
  let V := RA.View.pt l 1
  let h := Hist.one 1 Nat.zero_lt_one (Val.num 0, V)
  let m : Mem ℕ := FMap.single l ⟨h⟩
  have e : m.val l = some ⟨h⟩ := FMap.val_single_self ..
  obtain ⟨_, _, _, m', U, W, n, _, _, miss, _, hit⟩ :=
    stale_or_success (V := V) (w' := .num 1) e (Hist.chain_one 1 Nat.zero_lt_one _)
      (by simp [h, V]) (show Val.num 1 ≠ Val.num 0 by simp)
  have step := hit.choose_spec.1
  obtain ⟨_, loc, _⟩ := Atomic.cas_ne_none (step.trans_ne (Option.some_ne_none _))
  exact ⟨m', V, U, W, n, miss, (mismatch_iff loc).2 ((mismatch_iff loc).1 miss), hit⟩
