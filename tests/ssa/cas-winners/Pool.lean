module

import Silmaril.SSA.CASWinners.Flip.Thms

/-! The two orders of Neel Krishnaswami's §6 `flip_cas`. -/

open SSA RAV CASWinners

-- First observe the number returned by unshare, before testing it for equality.
example (m : Mem ℕ) (V : RA.View ℕ) (x : Val ℕ) :
    (∃ B U n, RPoolExitsV (Atomic.mach ℕ)
      (St.init (Flip.program id), Views.init V) m B x U n) ↔ x = .num 1 ∨ x = .num 2 :=
  Flip.exits_iff (Flip.supported (fun _ _ => rfl))

-- Now return precisely the truth value observed by the program.
private def isOne (x : Val ℕ) : Bool := decide (x = .num 1)

private theorem equivariant (π : Nom.FinPerm ℕ) (x : Val ℕ) :
    π • isOne x = isOne (π • x) := by
  cases x <;> rfl

example (m : Mem ℕ) (V : RA.View ℕ) (b : Bool) :
    ∃ B U n, Flip.Counted (St.init (Flip.program isOne), Views.init V) m B b U n 1 := by
  have hs := Flip.supported equivariant
  obtain ⟨B, U, n, run⟩ := (Flip.exits_iff (m := m) (V := V) (x := b) hs).2
    (by cases b <;> decide)
  obtain ⟨k, counted⟩ := Flip.counted_iff.2 run
  exact ⟨B, U, n, (Flip.exactly_one hs counted).1 ▸ counted⟩

-- Every schedule of the closed pool terminates, without assuming fairness.
example (m : Mem ℕ) (V : RA.View ℕ) :
    let c := (St.init (Flip.program isOne), Views.init V)
    ¬ RPoolFaults (Atomic.mach ℕ) c m ∧ ¬ RPoolDeadlocks9BA (Atomic.mach ℕ) c m ∧
      ¬ RPoolDiverges (Atomic.mach ℕ) c m :=
  Flip.total (Flip.supported equivariant) m V

-- Both observations in the unmodified scheduler, with its own step count.
example (m : Mem ℕ) (V : RA.View ℕ) (b : Bool) :
    ∃ B U n, RPoolExitsN9BA (Atomic.mach ℕ) 9 (St.init (Flip.program isOne), Views.init V) m B b U n := by
  have hs := Flip.supported equivariant
  obtain ⟨B, U, n, run⟩ := (Flip.exits_iff (m := m) (V := V) (x := b) hs).2
    (by cases b <;> decide)
  obtain ⟨k, counted⟩ := run.exitsN
  exact ⟨B, U, n, Flip.length hs counted ▸ counted⟩
