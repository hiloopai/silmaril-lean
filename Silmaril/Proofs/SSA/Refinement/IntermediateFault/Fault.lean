module

public import Silmaril.SSA.Refinement.IntermediateFault.Defs
import Silmaril.Proofs.SSA.Refinement.IntermediateFault.Setup
import Silmaril.Proofs.SSA.Refinement.IntermediateFault.Replay

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.11
at `1df3cb17934d33043540b19d20eeca6dc938c1b3`. See `NOTICES/KrishnaswamiSSA`.
Silmaril's concrete instance of the third-thread obstruction to deriving
soundness of the intermediate pool from the validity of two replacements.
-/

public section
noncomputable section

namespace SSA.Refinement.IntermediateFault

open Nom SepAlg Pool
open scoped ProdAlg Pointwise

attribute [local instance] tokens parts

variable {w w' : World} {D B : Finset ℕ} {p : Resource} {c : Program} {k : Op}
  {Post : Finset ℕ → Set (PUnit × Resource)} {Sp : Finset ℕ → Set Resource}

namespace Proofs

open Machine.DetCounter (join_held supp_tok)

variable {σ : Config}

private theorem discard_step : Pool.Step machine sem middle emp 1 ∅ ∅ discarded := by
  have ht : middle.pool.val 1 = some (call .spend child, owned) := by simp [middle, Cfg.setThr]
  have hs := call_step (w' := .absent) ht middle_fits (.inl ⟨rfl, rfl⟩)
  rwa [middle, Cfg.setThr_setThr] at hs

private theorem stop_step (ht : σ.pool.val 1 = some (child, p)) (htk : σ.tok.val 1 = some .unit)
    (he : σ.th.val 1 = some (.unit, .running)) (hp : p ∈ sem .unit) :
    Pool.Step machine sem σ emp 1 ∅ ∅ (deposit σ p) :=
  .stop ht htk he hp

private theorem join_step (ht : σ.pool.val 0 = some (receiver, handle))
    (he : σ.th.val 1 = some (.unit, .stopped p)) (hp : supp (𝔸 := ℕ) p = ∅) :
    Pool.Step machine sem σ emp 0 ∅ ∅ (collect σ p) := by
  have hj := TAct.join (sem := sem) 1 PUnit.unit p (join_comm (join_emp handle))
    he (join_comm (join_emp p))
  simpa [collect, hp] using Pool.Step.join (M := machine) (g := emp) ht hj

private theorem token : original.tok.val 1 = some .unit := by
  simp [original, Cfg.setThr, Cfg.setTok]

private theorem running : original.th.val 1 = some (.unit, .running) := by
  simp [original, Cfg.setThr, Cfg.setTok, Cfg.withTbl, Tbl.thIns]

theorem original_steps :
    Pool.Step machine sem original emp 1 ∅ ∅ (deposit original owned) ∧
    Pool.Step machine sem (deposit original owned) emp 0 ∅ ∅ (collect (deposit original owned) owned) := by
  refine ⟨stop_step entries.2.1 token running (.inl rfl), join_step ?_ ?_ ?_⟩
  · simpa [deposit, Cfg.dropThr, Cfg.withTbl, Cfg.dropTok] using entries.1
  · simp [deposit, Cfg.dropThr, Cfg.withTbl, Cfg.dropTok, Tbl.thIns]
  · simp [owned, supp_prod, supp_emp, supp_tok]

private theorem stop_entry : discarded.pool.val 1 = some (child, emp) := by
  simp [discarded, Cfg.setThr]

private theorem join_entry : (deposit discarded emp).pool.val 0 = some (receiver, handle) := by
  simpa [deposit, discarded, Cfg.setThr, Cfg.dropThr, Cfg.withTbl, Cfg.dropTok] using entries.1

theorem empty_deposit : (deposit discarded emp).th.val 1 = some (.unit, .stopped emp) := by
  simp [deposit, Cfg.dropThr, Cfg.withTbl, Cfg.dropTok, Tbl.thIns]

theorem middle_steps :
    Pool.Step machine sem middle emp 1 ∅ ∅ discarded ∧
    Pool.Step machine sem discarded emp 1 ∅ ∅ (deposit discarded emp) ∧
    Pool.Step machine sem (deposit discarded emp) emp 0 ∅ ∅ exposed :=
  ⟨discard_step, stop_step stop_entry token running (.inr rfl),
    join_step join_entry empty_deposit supp_emp⟩

theorem middle_reaches : (sys machine sem idle).Reach (names, middle, .unit) (names, exposed, .unit) := by
  obtain ⟨hs, ht, hj⟩ := middle_steps
  have h₁ := hs.fits middle_fits
  have h₂ := ht.fits h₁
  exact (Sys.Reach.step (silent middle_fits hs)).trans
    ((Sys.Reach.step (silent h₁ ht)).trans (Sys.Reach.step (silent h₂ hj)))

/-- Discarding the exclusive token leaves the *whole* empty of base resources. -/
private theorem discarded_fit : ∃ z, FitsAt sem discarded emp z ∧ z.1 = .absent := by
  obtain ⟨z, hz⟩ := fits
  obtain ⟨u, hf, hj, _⟩ := hz.hole entries.2.1
  have hu := (join_held hj).1
  have hh : FitsAt sem (discarded.hole 1 emp) emp u := by
    rw [discarded, Cfg.hole, Cfg.setThr_setThr]
    exact hf
  exact ⟨_, hh.fill stop_entry (join_comm (join_emp _)), hu⟩

theorem exposed_entry : exposed.pool.val 0 = some (call .spend done, emp) := by
  simp [exposed, collect, Cfg.setThr]

theorem exposed_fault : Fault machine sem exposed emp := by
  obtain ⟨u, hu, e⟩ := discarded_fit
  obtain ⟨v, hv, e'⟩ := middle_steps.2.1.fitsAt_fst hu (not_base_node stop_entry)
  obtain ⟨z, hz, e''⟩ := middle_steps.2.2.fitsAt_fst hv (not_base_node join_entry)
  refine .base exposed_entry hz.prod ?_
  rw [e'', e', e]
  rfl

end Proofs

end SSA.Refinement.IntermediateFault
