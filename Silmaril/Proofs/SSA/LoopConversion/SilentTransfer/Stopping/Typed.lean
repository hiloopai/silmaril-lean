module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Stopping.Defs
import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Detached.Finish
import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Multiple.Typed

/-! The multi-outcome loop comparison with workers ending in stop.
Independent proof for Neel Krishnaswami's SSA-v2 case (c).
See [the notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md). -/

namespace SSA.LoopConversion.SilentTransfer.Proofs.Stopping

open Nom SepAlg Machine Pool Designated.SC Designated.Ref Labels
open Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (ph : Private h) (ends : Terminates J h)

include ve vt vu vh ph ends

public theorem backward_of_stopping (le : Ordered J (t.ssubst (Labels.edge h)) (h.ssubst u))
    (ok : ∀ γ o, StoppingBatches (supp γ) (postD J γ o) (t.den γ)) :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) := by
  apply Multiple.backward_finished ve vt vu vh ph ends _ le
  intro γ o E _ D T i x p o' q names mem st fit n
  obtain ⟨m, large, workers⟩ := ok γ o E D T i x p o' q names mem st fit n
  exact ⟨m, large, fun V σ r y w path out kn gd hi => Detached.finishWorkers (workers V σ r y w path out) kn gd hi⟩

public theorem simulation_of_stopping (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)
    (ok : ∀ γ o, StoppingBatches (supp γ) (postD J γ o) (t.den γ)) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J := by
  have f := forward ve vt vu vh ph ends (fun γ x p m D g r => (sq γ x p m D g r).2.2.2)
  have b := backward_of_stopping ve vt vu vh ph ends (fun γ x p m D g r => (sq γ x p m D g r).2.2.1) ok
  exact (feedback_iff_infinite equivariantD16 noInventD16 Heap.w1 localActD16 ve vt vu vh sq (silent vh ph ends)).mpr
    ⟨fun γ x p m D g r => (b γ x p m D g r).shows.inf, fun γ x p m D g r => (f γ x p m D g r).shows.inf⟩

end SSA.LoopConversion.SilentTransfer.Proofs.Stopping
