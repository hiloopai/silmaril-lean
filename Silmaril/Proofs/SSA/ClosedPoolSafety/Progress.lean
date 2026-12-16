module

public import Silmaril.SSA.Krishnaswami.Thread.Pool.Thms
import Silmaril.SSA.Krishnaswami.Run.Sim.Thms

/-! Existence of concrete pool steps and exits from the original operational semantics. -/

public section

universe u

namespace SSA.ClosedPoolSafety.Proofs

open Nom Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {σ : St 𝔸 S X} {w : W}

theorem progress (hE : M.Equivariant) (hI : M.NoInvent)
    (hf : ¬ M.PoolFault σ w) (hb : ¬ M.PoolStuck σ w) :
    (∃ x, σ.Done x) ∨ (∃ i, σ.tree i = some ⊥) ∨ ∃ B σ' w', M.PoolStep σ w B σ' w' := by
  by_cases hd : ∃ i, σ.tree i = some ⊥
  · exact .inr (.inl hd)
  have hs : Supports (↑(supp (𝔸 := 𝔸) σ) : Set 𝔸) (body σ) := fun π hπ => by
    rw [smul_body, supp_supports σ π hπ]
  obtain ⟨_, _, _, hx⟩ := exists_exit (withSched_noInvent hI) hs
    (mt body_faults_iff.1 hf) (mt body_blocked_iff.1 hb) (mt body_diverges_iff.1 hd)
  obtain ⟨B, x | σ', w', hav, _⟩ := hx.avoiding (withSched_equivariant hE) (supp σ)
  · exact .inl ⟨x, (body_exits_inl.1 hav.exits).1⟩
  · exact .inr (.inr ⟨B, σ', w', body_exits_inr hav.exits hav.disjoint⟩)

theorem pool_exit (hE : M.Equivariant) (hI : M.NoInvent)
    (hf : ¬ M.withSched.Faults (run σ) w) (hb : ¬ M.withSched.Blocked (run σ) w)
    (hd : ¬ M.withSched.Diverges (run σ) w) : ∃ B x w', M.PoolExits σ w B x w' := by
  have hs : Supports (↑(supp (𝔸 := 𝔸) σ) : Set 𝔸) (run σ) := fun π hπ => by
    rw [smul_run, supp_supports σ π hπ]
  obtain ⟨_, _, _, hx⟩ := exists_exit (withSched_noInvent hI) hs hf hb hd
  obtain ⟨B, x, w', he, _⟩ := poolExits_of_exits hE hx
  exact ⟨B, x, w', he⟩

private theorem reaches_trans {σ' σ'' : St 𝔸 S X} {w' w'' : W}
    (hr : M.PoolReaches σ w σ' w') (hs : M.PoolReaches σ' w' σ'' w'') :
    M.PoolReaches σ w σ'' w'' := by
  induction hr with
  | refl => exact hs
  | step ht _ ih => exact .step ht (ih hs)

private theorem diverges_of_reaches {σ' : St 𝔸 S X} {w' : W}
    (hr : M.PoolReaches σ w σ' w') (hd : M.PoolDiverges σ' w') : M.PoolDiverges σ w := by
  obtain ⟨R, h, hR⟩ := hd
  refine ⟨fun σ w => M.PoolReaches σ w σ' w' ∨ R σ w, .inl hr, ?_⟩
  rintro τ v (ht | ht)
  · cases ht with
    | step hs hr => exact .inr ⟨_, _, _, hs, .inl hr⟩
    | refl =>
      rcases hR _ _ h with hb | ⟨_, _, _, hs, hr⟩
      · exact .inl hb
      · exact .inr ⟨_, _, _, hs, .inr hr⟩
  · rcases hR _ _ ht with hb | ⟨_, _, _, hs, hr⟩
    · exact .inl hb
    · exact .inr ⟨_, _, _, hs, .inr hr⟩

/-- Every finite execution prefix of a total program extends to an exit. -/
theorem total_progress (hE : M.Equivariant) (hI : M.NoInvent)
    (hf : ¬ M.withSched.Faults (run σ) w) (hb : ¬ M.withSched.Blocked (run σ) w)
    (hd : ¬ M.withSched.Diverges (run σ) w) {σ' : St 𝔸 S X} {w' : W}
    (hr : M.PoolReaches σ w σ' w') :
    ¬ M.PoolFault σ' w' ∧ ¬ M.PoolStuck σ' w' ∧ ¬ M.PoolDiverges σ' w' ∧
      ((∃ x, σ'.Done x) ∨ ∃ B τ v, M.PoolStep σ' w' B τ v) ∧
      ∃ B x v, M.PoolExits σ' w' B x v := by
  have nf : ¬ M.PoolFaults σ' w' := by
    rintro ⟨_, _, hs, he⟩
    exact hf (faults_of_poolFaults hE ⟨_, _, reaches_trans hr hs, he⟩)
  have nb : ¬ M.PoolDeadlocks σ' w' := by
    rintro ⟨_, _, hs, he⟩
    exact hb (blocked_of_poolDeadlocks hE ⟨_, _, reaches_trans hr hs, he⟩)
  have nd : ¬ M.PoolDiverges σ' w' := fun he =>
    hd (diverges_of_poolDiverges hE (diverges_of_reaches hr he))
  have hex := pool_exit hE hI (mt (faults_run_iff hE).1 nf)
    (mt (blocked_run_iff hE).1 nb) (mt (diverges_run_iff hE).1 nd)
  refine ⟨fun he => nf ⟨_, _, .refl _ _, he⟩, fun he => nb ⟨_, _, .refl _ _, he⟩, nd, ?_, hex⟩
  obtain ⟨_, _, _, hx⟩ := hex
  cases hx with
  | done hy => exact .inl ⟨_, hy⟩
  | step ht _ => exact .inr ⟨_, _, _, ht⟩

end SSA.ClosedPoolSafety.Proofs
