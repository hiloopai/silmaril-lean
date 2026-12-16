module

public import Silmaril.SSA.Refinement.IntermediateFault.Defs
import Silmaril.Proofs.SSA.Refinement.IntermediateFault.Setup
import Silmaril.Proofs.SSA.Refinement.IntermediateFault.Replay
import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms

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

theorem middle_deposit :
    (sys machine sem idle).Reach (names, middle, .unit) (names, deposit discarded emp, .unit) :=
  (Sys.Reach.step (silent middle_fits middle_steps.1)).trans
    (Sys.Reach.step (silent (middle_steps.1.fits middle_fits) middle_steps.2.1))

private theorem deposit_fits : Fits sem (deposit discarded emp) emp :=
  middle_steps.2.1.fits (middle_steps.1.fits middle_fits)

theorem middle_reaches :
    (sys machine sem idle).Reach (names, middle, .unit) (names, exposed, .unit) :=
  middle_deposit.trans (Sys.Reach.step (silent deposit_fits middle_steps.2.2))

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

theorem middle_not_sound : ¬ Sound machine sem idle (names, middle, .unit) :=
  fun h => (h.reach middle_reaches).here.nofault exposed_fault.lfault

theorem original_not_good : ¬ GoodRev machine sem names original emp := by
  intro h
  apply middle_not_sound
  exact GoodRev.sound (h.setThr entries.2.1 child_le.safe' subset_rfl permits.1)

theorem middle_known : Known idle names middle .unit :=
  known.setThr entries.2.1 child_le.safe'.supports

theorem child_valid :
    ValidRuns machine sem (fun _ => ∅) (fun _ => sem .unit) D (call .spend child) owned :=
  replacement_safe.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)

theorem return_valid :
    ValidRuns machine sem (fun _ => Set.univ) (fun _ => ∅) D done emp :=
  done_safe.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)

/-- After the empty deposit, precisely 0 and 2 are live. Apply Krishnaswami's
two-thread theorem at this reachable state to rule out validity of 0. -/
theorem receiver_not_valid : ¬ ValidRuns machine sem Post (fun _ => ∅) names receiver handle := by
  intro hv
  let σ := deposit discarded emp
  have hk := Known.reach Machine.DetCounter.tok_w1 middle_deposit middle_known
  have hret : σ.pool.val 2 = some (done, emp) := by
    simpa [σ, deposit, discarded, Cfg.setThr, Cfg.dropThr, Cfg.withTbl, Cfg.dropTok] using entries.2.2
  have hdom : σ.pool.dom ⊆ {0, 2} := by
    simp [σ, deposit, discarded, Cfg.setThr, Cfg.dropThr, Cfg.withTbl, Cfg.dropTok, live.1, names]
    decide
  have noStop (o : Option PUnit) : StopOk sem (fun _ => ∅) o := by cases o <;> simp [StopOk]
  have sound : Sound machine sem idle (names, σ, .unit) :=
    ValidRuns.sound_two Machine.DetCounter.tok_w1 (fun a => (localAct a).persAct) equivariant
      noInvent sem_equivariant hv return_valid subset_rfl subset_rfl join_entry hret hdom
      live.2 hk deposit_fits (noStop _) (noStop _)
  exact (sound.step (silent deposit_fits middle_steps.2.2)).here.nofault exposed_fault.lfault

/-- A complete run in which the receiver keeps the token when it spends. -/
theorem original_ends : ∃ σ, Ends machine sem idle names original .unit σ .unit ∧
    σ.out.val 0 = some (.unit, owned) ∧ σ.out.val 2 = some (.unit, emp) := by
  let a := deposit original owned
  let b := collect a owned
  let c := b.setThr 0 done owned
  let d := (c.dropThr 0).putOut 0 .unit owned
  let e := (d.dropThr 2).putOut 2 .unit emp
  obtain ⟨s₁, s₂⟩ := original_steps
  have fa := s₁.fits fits
  have fb := s₂.fits fa
  have s₃ : Pool.Step machine sem b emp 0 ∅ ∅ c :=
    call_step (k := .spend) (p := owned) (by simp [b, collect, Cfg.setThr]) fb (.inl ⟨rfl, rfl⟩)
  have s₄ : Pool.Step machine sem c emp 0 ∅ ∅ d := .ret (by simp [c, Cfg.setThr, done])
  have s₅ : Pool.Step machine sem d emp 2 ∅ ∅ e := .ret (by
    simpa [d, c, b, a, collect, deposit, Cfg.putOut, Cfg.dropThr, Cfg.dropTok, Cfg.setThr,
      Cfg.withTbl, done] using entries.2.2)
  have fc := s₃.fits fb
  have fd := s₄.fits fc
  refine ⟨e, ⟨?_, names, ?_⟩, ?_, ?_⟩
  · simp [e, d, c, b, a, collect, deposit, Cfg.putOut, Cfg.dropThr, Cfg.dropTok, Cfg.setThr,
      Cfg.withTbl, live.1, names]
    decide
  · exact (Sys.Reach.step (silent fits s₁)).trans ((Sys.Reach.step (silent fa s₂)).trans
      ((Sys.Reach.step (silent fb s₃)).trans ((Sys.Reach.step (silent fc s₄)).trans
        (Sys.Reach.step (silent fd s₅)))))
  · simp [e, d, Cfg.putOut, Cfg.dropThr]
  · simp [e, Cfg.putOut]

end Proofs

end SSA.Refinement.IntermediateFault
