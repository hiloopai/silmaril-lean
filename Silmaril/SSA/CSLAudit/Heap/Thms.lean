module

public import Silmaril.SSA.SeparationInstitution.Concurrent.Thms
public import Silmaril.SSA.ClosedPoolSafety.Conflict.Thms
import Silmaril.Proofs.SSA.CSLAudit.Heap.Progress

/-!
# Progress of institutional contracts in Neel Krishnaswami’s standard heap

These proofs adapt `ClosedPoolSafety.Standard` to semantic premises. See
`docs/ssa/guides/ssa-closed-pool-safety.md` for the source claim, proof of
the conflicting inhales, and attribution.
-/

public section

namespace Silmaril.SSA.SeparationInstitution.Concurrent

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
    Concurrent.Valid (EffSem.std equivariant noInvent Heap.w1 localAct) j :=
  Silmaril.Proofs.SSA.CSLAudit.Heap.valid_heap hd

/-- Enabled does not entail that a ghost action offers any outcome. -/
theorem RegionEffects.nb_prefix {Es : EffSem (model 𝔸)}
    (he : RegionEffects Es (.arr A Q φ) r P ε) (hn : ε.has .nb)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : Owned (thr 𝔸)) ∈ P.sat PUnit.unit)
    (hj : Join h g w) (run : (model 𝔸).M.PoolReaches (closedPool r) w σ v) :
    (∀ i t, σ.tree i = some t → ¬ Ended t → σ.Enabled i) ∧
      ((model 𝔸).M.PoolStuck σ v ↔ unavailableInhale σ v) :=
  Silmaril.Proofs.SSA.CSLAudit.Heap.RegionEffects.nb_prefix he hn hp hj run

/-- Necessary and sufficient availability check on reachable heaps only. -/
theorem RegionEffects.nb_iff {Es : EffSem (model 𝔸)}
    (he : RegionEffects Es (.arr A Q φ) r P ε) (hn : ε.has .nb)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : Owned (thr 𝔸)) ∈ P.sat PUnit.unit) (hj : Join h g w) :
    ¬ (model 𝔸).M.withSched.Blocked (run (closedPool r)) w ↔
      ∀ τ u, (model 𝔸).M.PoolReaches (closedPool r) w τ u → ¬ unavailableInhale τ u :=
  Silmaril.Proofs.SSA.CSLAudit.Heap.RegionEffects.nb_iff he hn hp hj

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
      ∃ B x u, (model 𝔸).M.PoolExits σ v B x u :=
  Silmaril.Proofs.SSA.CSLAudit.Heap.Region.total_prefix ht hp hj reach

/-- An inhabited institutional contract with the effect of return. Its partial
reading is valid but it can block and the corresponding total reading fails. -/
theorem partial_nb_can_block (w : Heap 𝔸) :
    let P := (Ref.obsA (thr 𝔸) [] ⊤ ∅).star .emp
    let L := LTyR.arr .unit ((Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star .top) Fx.one
    let r := Conflict.program (𝔸 := 𝔸)
    (((emp, emp), Obs.obs ⊤ ∅) : Owned (thr 𝔸)) ∈ P.sat PUnit.unit ∧
      Region .part L r P ∧ RegionEffects (EffSem.std equivariant noInvent Heap.w1 localAct) L r P Fx.one ∧
      Fx.one.has .nb ∧ (model 𝔸).M.withSched.Blocked (run (closedPool r)) w ∧ ¬ Region .tot L r P :=
  Silmaril.Proofs.SSA.CSLAudit.Heap.partial_nb_can_block w

end Silmaril.SSA.SeparationInstitution.Concurrent
