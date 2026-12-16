module

public import Silmaril.SSA.DeadlockOutcomes.Fair.Defs
public import Silmaril.SSA.DeadlockOutcomes.Locks.Thms

/-! Connect the new blocked outcome to the existing fair handler for Neel Krishnaswami's pools. -/

public section

universe u

namespace SSA.DeadlockOutcomes.Proofs

open Nom FairPools

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {m : FairPools.Mode} {σ : St 𝔸 S X} {w : W}

private theorem history_iff {τ : St 𝔸 S X} {v : W} :
    (∃ xs B, History M (σ, w) xs B (τ, v)) ↔ M.PoolReaches σ w τ v := by
  constructor
  · have aux : ∀ c d xs B, History (X := X) M c xs B d → M.PoolReaches c.1 c.2 d.1 d.2 := by
      intro c d xs B h
      induction h with
      | nil => exact .refl _ _
      | cons hs _ ih => exact .step (poolStep_iff.mpr ⟨_, hs⟩) ih
    rintro ⟨xs, B, h⟩
    exact aux _ _ _ _ h
  · intro hr
    induction hr with
    | refl => exact ⟨[], ∅, .nil _⟩
    | step hs _ ih =>
      obtain ⟨_, h⟩ := poolStep_iff.mp hs
      obtain ⟨_, _, ht⟩ := ih
      exact ⟨_, _, .cons h ht⟩

/-- Weak and strong deadline scheduling preserve *all* finite blocked observations. -/
theorem fairBlocked_iff : FairBlocked M m σ w ↔ M.PoolDeadlocks σ w := by
  constructor
  · rintro (⟨xs, B, τ, v, h, _, hd, hn⟩ | ⟨τ, v, i, k, x, κ, hs, ht, he⟩)
    · exact ⟨τ, v, history_iff.mp ⟨xs, B, h⟩, .inl ⟨hd, hn⟩⟩
    · exact ⟨τ, v, (selects_iff.mp hs).1, .inr ⟨i, k, x, κ, ht, he⟩⟩
  · rintro ⟨τ, v, hr, (h | ⟨i, k, x, κ, ht, he⟩)⟩
    · obtain ⟨xs, B, hh⟩ := history_iff.mpr hr
      exact .inl ⟨xs, B, τ, v, hh, hh.allowed m, h⟩
    · exact .inr ⟨τ, v, i, k, x, κ, selects_iff.mpr ⟨hr, _, ht, τ.enabledT_base k x κ⟩, ht, he⟩

theorem legacy_fair : legacy (fair M m σ w) = runFair M m σ w := by
  classical
  unfold legacy runFair
  change (if FairPools.Faults M m (σ, w) then none else some _) = _
  split
  · rfl
  · congr 1
    ext a
    cases a <;> simp [fair, embed]

/-- Fairness only filters divergence. A thread at bottom requires no infinite history. -/
theorem fair_eq (hE : M.Equivariant) :
    fair M m σ w = {a ∈ pool M σ w |
      a = .diverge → ReachesBottom M (σ, w) ∨ FairPath M m (σ, w)} := by
  ext a
  cases a with
  | exit r => simp [fair, pool, exits_iff]
  | fault => simp [fair, pool, faults_iff]
  | deadlock => simp [fair, pool, fairBlocked_iff]
  | diverge =>
    simp only [fair, pool, Set.mem_ofPred_eq, true_implies, ← diverges_iff]
    exact ⟨fun hd => ⟨(Machine.diverges_run_iff hE).mp (hd.run hE), hd⟩, And.right⟩

/-- If the raw pool cannot diverge, fairness changes none of the four observations. -/
theorem fair_of_no_divergence (hE : M.Equivariant) (hn : ¬ M.PoolDiverges σ w) :
    fair M m σ w = pool M σ w := by
  rw [fair_eq hE]
  ext a
  exact ⟨And.left, fun ha => ⟨ha, fun eq => (hn (show .diverge ∈ pool M σ w from eq ▸ ha)).elim⟩⟩

/-- The deadlock introduced by exchanging the acquisitions survives both policies. -/
theorem fair_locks (hE : M.Equivariant) (swap : Bool) :
    fair M m (St.init (Locks.program swap)) w = Locks.results swap w := by
  have hn : .diverge ∉ pool M (St.init (Locks.program swap)) w := by
    rw [Locks.program_outcomes]
    simp [Locks.results]
  rw [fair_of_no_divergence hE hn, Locks.program_outcomes]

end SSA.DeadlockOutcomes.Proofs
