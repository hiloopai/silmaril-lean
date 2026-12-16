module

import Silmaril.SSA.CASWinners.Thms
import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Inst.Thms

/-! An exclusive bit in Neel Krishnaswami's concrete lock instance. -/

open SSA RAV RAV.Atomic.Counting CASOutcomes CASWinners
open RAV.Atomic (bitAt bitAt_excl atTok opA vstar)
open scoped ProdAlg

private def J := bitAt (IFam ℕ) (IFml ℕ) 2

private theorem exclusive : Exclusive J :=
  fun _ _ _ _ a b => bitAt_excl a b

-- Location 1 protects the bit at 2. At the acquiring view, unlock must
-- succeed even after interleaving with other pool actions during the tenure.
example {i : Thr ℕ} {c d : St ℕ (Atomic.asig ℕ) Bool × Views ℕ}
    {m₀ m n : Mem ℕ} {V : RA.View ℕ} {h : Hist ℕ}
    (e : m₀.val 1 = some ⟨h⟩) (hc : h.Chain)
    (take : Step 1 (.num 0) (.num 1) V m₀ (.inr .unit) (c.2.view i) m)
    (rest : Tenure isem iapp (.lock 2) J 1 i c m d n) :
    MustWrite 1 (.num 1) (.num 0) (d.2.view i) n :=
  tenure_after_take (flipSem.lock 2) isem_mono exclusive e hc take rest

-- A compatible snapshot alone cannot replace the acquisition history.
example : ∃ V m, Owns isem iapp (.lock 2) J 1 1 V m ∧
    Step 1 (.num 1) (.num 0) V m (.inl (.num 0)) V m := by
  obtain ⟨V, _, _, m, _, _, own, miss, _⟩ :=
    exclusive_snapshot (flipSem (𝔸 := ℕ)) (show 1 ≠ 2 by decide)
  exact ⟨V, m, own, miss⟩

-- No success-only postcondition for the returning unlock with this precondition.
example (s : Finset ℕ) :
    ¬ Atomic.Protocols.ATriple isem iapp s (vstar (atTok (IFml ℕ) 1 1 (.lock 2)) J)
      (opA (IFml ℕ) (.inr .cas) (1, .num 1, .num 0))
      (fun b _ => { _p | b = Sum.inr PUnit.unit }) := by
  intro tr
  obtain ⟨_, _, _, _, _, _, ⟨p, _, _, _, _, pre, _⟩, _⟩ :=
    exclusive_snapshot (flipSem (𝔸 := ℕ)) (show 1 ≠ 2 by decide)
  exact Sum.inl_ne_inr (triple_admits_miss (flipSem.lock 2) tr pre)
