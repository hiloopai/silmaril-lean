module

public import Silmaril.SSA.SeparationInstitution.Concurrent.Thms
public import Silmaril.SSA.ClosedPoolSafety.Conflict.Thms

/-!
# Progress of institutional contracts in Neel Krishnaswami’s standard heap

These proofs adapt `ClosedPoolSafety.Standard` to semantic premises. See
`docs/ssa/guides/ssa-closed-pool-safety.md` for the source claim, proof of
the conflicting inhales, and attribution.
-/

public section

namespace Silmaril.Proofs.SSA.CSLAudit.Heap

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Machine
open _root_.SSA.ClosedPoolSafety _root_.SSA.Std
open Silmaril.SSA.SeparationInstitution Silmaril.SSA.SeparationInstitution.Concurrent
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {A : Std.sig.Ty}
  {Q : CAssn (thr 𝔸) [A]} {P : CAssn (thr 𝔸) []} {φ ε : Fx}
  {r : CTm (thr 𝔸) [] (.arr A) .reg} {h g w v : Heap 𝔸}
  {σ : St 𝔸 (model 𝔸).sig ((model 𝔸).ty A)}

/-- Every rule, including transfer by equality, in the standard heap model. -/
theorem valid_heap {j : CJudg (thr 𝔸) (eff 𝔸)}
    (hd : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j) :
    Concurrent.Valid (EffSem.std equivariant noInvent Heap.w1 localAct) j := by
  exact (valid_iff _ _).mpr (standard_valid hd)

/-- Enabled does not entail that a ghost action offers any outcome. -/
theorem RegionEffects.nb_prefix {Es : EffSem (model 𝔸)}
    (he : RegionEffects Es (.arr A Q φ) r P ε) (hn : ε.has .nb)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : Owned (thr 𝔸)) ∈ P.sat PUnit.unit)
    (hj : Join h g w) (run : (model 𝔸).M.PoolReaches (closedPool r) w σ v) :
    (∀ i t, σ.tree i = some t → ¬ Ended t → σ.Enabled i) ∧
      ((model 𝔸).M.PoolStuck σ v ↔ unavailableInhale σ v) := by
  obtain ⟨live, ready⟩ := effect_enabled (𝓔 := eff 𝔸) (ε := ε) equivariant Heap.w1 localAct
    (region_effects.mp he) hn hp hj run
  refine ⟨live, ?_, ?_⟩
  · rintro (⟨unfinished, disabled⟩ | ⟨i, k, a, κ, ht, empty⟩)
    · exact ready.elim (fun x => (unfinished x).elim) (fun ⟨i, hi⟩ => (disabled i hi).elim)
    · exact ⟨i, k, a, κ, ht, (step_empty_iff _ _).mp empty⟩
  · rintro ⟨i, k, a, κ, ht, empty⟩
    exact .inr ⟨i, k, a, κ, ht, (step_empty_iff _ _).mpr empty⟩

/-- Necessary and sufficient availability check on reachable heaps only. -/
theorem RegionEffects.nb_iff {Es : EffSem (model 𝔸)}
    (he : RegionEffects Es (.arr A Q φ) r P ε) (hn : ε.has .nb)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : Owned (thr 𝔸)) ∈ P.sat PUnit.unit) (hj : Join h g w) :
    ¬ (model 𝔸).M.withSched.Blocked (run (closedPool r)) w ↔
      ∀ τ u, (model 𝔸).M.PoolReaches (closedPool r) w τ u → ¬ unavailableInhale τ u := by
  rw [blocked_run_iff (withGhost_equivariant equivariant)]
  constructor
  · intro nb τ u reach bad
    exact nb ⟨τ, u, reach, (RegionEffects.nb_prefix he hn hp hj reach).2.mpr bad⟩
  · rintro avail ⟨τ, u, reach, bad⟩
    exact avail τ u reach ((RegionEffects.nb_prefix he hn hp hj reach).2.mp bad)

/-- Totality with discharged obligations gives both the full framed scheduler
contract and progress from the same prefix, irrespective of the effect. -/
theorem Region.total_prefix
    (ht : Region .tot (.arr A ((Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : Owned (thr 𝔸)) ∈ P.sat PUnit.unit)
    (hj : Join h g w) (reach : (model 𝔸).M.PoolReaches (closedPool r) w σ v) :
    Native.Runs (model 𝔸).M.withSched .tot (run (closedPool r)) {h} (plus (exitPostT Q)) ∧
      ¬ (model 𝔸).M.PoolFault σ v ∧ ¬ (model 𝔸).M.PoolStuck σ v ∧
      ¬ (model 𝔸).M.PoolDiverges σ v ∧
      ((∃ x, σ.Done x) ∨ ∃ B τ u, (model 𝔸).M.PoolStep σ v B τ u) ∧
      ∃ B x u, (model 𝔸).M.PoolExits σ v B x u := by
  have tr := (model 𝔸).mt_sub.withSched.tripleTotal
    ((region_tot.mp ht).run_tripleTotal equivariant Heap.w1 (Pre := {h}) (by rintro _ rfl; exact hp))
  obtain ⟨nd, nb⟩ := tr.2 h rfl g w hj
  exact ⟨(Native.runs_iff ..).mpr tr, total_progress (withGhost_equivariant equivariant)
    (withGhost_noInvent noInvent Heap.w1) (tr.1 h rfl g w hj).1 nb nd reach⟩

/-- An inhabited institutional contract with the effect of return. Its partial
reading is valid but it can block and the corresponding total reading fails. -/
theorem partial_nb_can_block (w : Heap 𝔸) :
    let P := (Ref.obsA (thr 𝔸) [] ⊤ ∅).star .emp
    let L := LTyR.arr .unit ((Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star .top) Fx.one
    let r := Conflict.program (𝔸 := 𝔸)
    (((emp, emp), Obs.obs ⊤ ∅) : Owned (thr 𝔸)) ∈ P.sat PUnit.unit ∧
      Region .part L r P ∧ RegionEffects (EffSem.std equivariant noInvent Heap.w1 localAct) L r P Fx.one ∧
      Fx.one.has .nb ∧ (model 𝔸).M.withSched.Blocked (run (closedPool r)) w ∧ ¬ Region .tot L r P := by
  have ok := valid_heap (conflict_typed (𝔸 := 𝔸))
  have hb := blocked_of_poolDeadlocks (withGhost_equivariant equivariant) (conflict_blocked w)
  refine ⟨conflict_initial, ok.1, ok.2, trivial, hb, fun ht => ?_⟩
  have tr := (model 𝔸).mt_sub.withSched.tripleTotal
    ((region_tot.mp ht).run_tripleTotal equivariant Heap.w1 (Pre := {emp})
      (by rintro _ rfl; exact conflict_initial))
  exact (tr.2 emp rfl w w (join_comm (join_emp w))).2 hb

end Silmaril.Proofs.SSA.CSLAudit.Heap
