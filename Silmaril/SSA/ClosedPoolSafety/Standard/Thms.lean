module

public import Silmaril.SSA.ClosedPoolSafety.Standard.Defs
import Silmaril.Proofs.SSA.ClosedPoolSafety.Standard.Heap

/-!
# T1 and T1′ in Neel Krishnaswami's standard heap model

With effect transfer by equality, see `standard_blocked_iff` for the exact
obstruction and `standard_nonblocking` for a sufficient condition. Without
effect transfer, `standard_progress` uses the effect alone.
-/

public section

namespace SSA.ClosedPoolSafety

open Nom SepAlg Ref SSA.Std Machine
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- In the full ghost machine only an unavailable inhale has an empty set of outcomes. -/
theorem step_empty_iff (a : (model 𝔸).sig.Act) (w : Heap 𝔸) :
    (model 𝔸).M.step a w = some ∅ ↔ ¬ hasResources w a :=
  Proofs.step_empty_iff a w

/-- A base action with the availability test can never have an empty outcome set. -/
theorem available_step (a : (model 𝔸).sig.Act)
    (ha : availableAction (𝔸 := 𝔸) ⟨.inl a.kind, a.arg⟩) (w : Heap 𝔸) :
    (model 𝔸).Mt.step a w ≠ some ∅ :=
  Proofs.available_step a ha w

/-- T1 with the standard predicates and heap equations, without equality hypotheses. -/
theorem standard_valid {j : CJudg (thr 𝔸) (eff 𝔸)}
    (hd : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j) :
    j.Valid (EffSem.std equivariant noInvent Heap.w1 localAct) :=
  Proofs.standard_valid hd

variable {A : sig.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
  {r : CTm (thr 𝔸) [] (.arr A) .reg} {ε : Fx} {h g w w' : Heap 𝔸}
  {σ : St 𝔸 (model 𝔸).sig ((model 𝔸).ty A)}

/-- T1′ in partial mode, including the postcondition and the frame. -/
theorem standard_triple {Pre : Set (Heap 𝔸)}
    (hd : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part (.arr A Q φ) r P ε))
    (hp : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat PUnit.unit) :
    (model 𝔸).M.withSched.Triple (run (closedPool r)) Pre (plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  (model 𝔸).mt_sub.withSched.triple (CValidReg.run_triple equivariant Heap.w1 (standard_valid hd).1 hp)

/-- T1′ in total mode, with no condition on the effect. -/
theorem standard_tripleTotal {Pre : Set (Heap 𝔸)}
    (hd : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .tot (.arr A ((Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε))
    (hp : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat PUnit.unit) :
    (model 𝔸).M.withSched.TripleTotal (run (closedPool r)) Pre (plus (exitPostT Q)) :=
  (model 𝔸).mt_sub.withSched.tripleTotal
    (CValidRegT.run_tripleTotal equivariant Heap.w1 (standard_valid hd).1 hp)

/-- With all original rules and effects, every live thread is enabled at every reachable pool. -/
theorem standard_enabled {μ : Mode}
    (hd : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (.arr A Q φ) r P ε)) (hnb : ε.has .nb)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat PUnit.unit)
    (hj : Join h g w) (hr : (model 𝔸).M.PoolReaches (closedPool r) w σ w') :
    (∀ i t, σ.tree i = some t → ¬ Ended t → σ.Enabled i) ∧
    ((∃ x, σ.Done x) ∨ ∃ i, σ.Enabled i) :=
  Proofs.standard_enabled hd hnb hp hj hr

/-- With all original rules and effects, this is the exact obstruction to all-runs progress. -/
theorem standard_stuck_iff {μ : Mode}
    (hd : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (.arr A Q φ) r P ε)) (hnb : ε.has .nb)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat PUnit.unit)
    (hj : Join h g w) (hr : (model 𝔸).M.PoolReaches (closedPool r) w σ w') :
    (model 𝔸).M.PoolStuck σ w' ↔ unavailableInhale σ w' :=
  Proofs.standard_stuck_iff hd hnb hp hj hr

/-- Exact characterization of a blocked run of the full scheduler. -/
theorem standard_blocked_iff {μ : Mode}
    (hd : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (.arr A Q φ) r P ε)) (hnb : ε.has .nb)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat PUnit.unit)
    (hj : Join h g w) :
    (model 𝔸).M.withSched.Blocked (run (closedPool r)) w ↔
      ∃ τ v, (model 𝔸).M.PoolReaches (closedPool r) w τ v ∧ unavailableInhale τ v :=
  Proofs.standard_blocked_iff hd hnb hp hj

/-- No reachable fault or stuck pool with the original effect interpretation.
Only inhalations in the denoted tree need the availability condition. -/
theorem standard_nonblocking {μ : Mode}
    (hd : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (.arr A Q φ) r P ε))
    (hnb : ε.has .nb) (ha : Acts availableAction (r.den PUnit.unit))
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat PUnit.unit)
    (hj : Join h g w) :
    ¬ (model 𝔸).M.PoolFaults (closedPool r) w ∧ ¬ (model 𝔸).M.PoolDeadlocks (closedPool r) w :=
  Proofs.standard_nonblocking hd hnb ha hp hj

/-- Every reachable configuration is done or can step, and has a finite exit. -/
theorem standard_total_progress
    (hd : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .tot (.arr A ((Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε))
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat PUnit.unit)
    (hj : Join h g w) (hr : (model 𝔸).M.PoolReaches (closedPool r) w σ w') :
    ¬ (model 𝔸).M.PoolFault σ w' ∧ ¬ (model 𝔸).M.PoolStuck σ w' ∧
      ¬ (model 𝔸).M.PoolDiverges σ w' ∧
      ((∃ x, σ.Done x) ∨ ∃ B τ v, (model 𝔸).M.PoolStep σ w' B τ v) ∧
      ∃ B x v, (model 𝔸).M.PoolExits σ w' B x v :=
  Proofs.standard_total_progress hd hp hj hr

/-- Without effect transfer, every reachable configuration admits the progress alternatives. -/
theorem standard_progress {Ax : CAx (thr 𝔸)} {μ : Mode}
    (hd : CDerOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect (.reg μ (.arr A Q φ) r P ε))
    (hnb : ε.has .nb)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat PUnit.unit)
    (hj : Join h g w) (hr : (model 𝔸).M.PoolReaches (closedPool r) w σ w') :
    ¬ (model 𝔸).M.PoolFault σ w' ∧ ¬ (model 𝔸).M.PoolStuck σ w' ∧
      ((∃ x, σ.Done x) ∨ (∃ i, σ.tree i = some ⊥) ∨ ∃ B σ' v, (model 𝔸).M.PoolStep σ w' B σ' v) :=
  Proofs.standard_progress hd hnb hp hj hr

end SSA.ClosedPoolSafety
