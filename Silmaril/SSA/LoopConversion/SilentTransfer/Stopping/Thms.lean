module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Stopping.Defs
import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Detached.Stop
import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Detached.Finish
import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Stopping.Typed

/-! The multi-outcome loop comparison with workers ending in stop.
Independent proof for Neel Krishnaswami's SSA-v2 case (c).
See [the notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[the guide](../../../../../docs/ssa/ssa-v2/comparisons/loop-stopping.md). -/

public section
namespace SSA.LoopConversion.SilentTransfer

open Pool Nom SepAlg
open scoped ProdAlg

section Stop

variable {A F W X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig} [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}
  {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {σ : Cfg A S W F X} {a : A} {p : Part A W F} {Q : F}

/-- A running worker can post its part to the thread table now, keeping
the possibility of infinitely many observer marks on one run. -/
theorem stop_marks {D : Finset A} {q : E.Q} {z : Part A W F}
    (fit : FitsAt sem σ (E.part q) z) (res : supp z.1 ⊆ D) (idKnown : a ∈ D)
    (atStop : σ.pool.val a = some (Tree.stopT, p)) (tok : σ.tok.val a = some Q)
    (att : σ.th.val a = some (Q, .running)) (post : p ∈ sem Q) :
    let τ := ((σ.withTbl (σ.toTbl.thIns a (Q, .stopped p))).dropThr a).dropTok a
    (sys M sem E).step (D, σ, q) (D, τ, q) ∧
      ((sys M sem E).Inf (D, σ, q) ↔ (sys M sem E).Inf (D, τ, q)) :=
  Proofs.Detached.stop_marks fit res idKnown atStop tok att post

end Stop

open Designated.SC Designated.Ref Labels
open Designated.SC.Std
open SSA.Std (sigD16)

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

/-- At an infinitely marked cut, the remaining workers can finish
without consuming the root's outbox or taking an observer move. -/
theorem finish_workers {Y : Type} [Nominal A Y]
    {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q] {q : E.Q}
    {σ : Cfg A (model A).sig (Heap A) (thr A).Fml Y} {D : Finset A}
    (ok : StoppingWorkers σ) (kn : Known E D σ q) (gd : GoodRev (model A).Mt (thr A).sem D σ (E.part q))
    (hi : (sys (model A).Mt (thr A).sem E).Inf (D, σ, q)) :
    ∃ U τ, (sys (model A).Mt (thr A).sem E).SReach (D, σ, q) (U, τ, q) ∧
      τ.out = σ.out ∧ τ.pool.dom = ∅ ∧ (sys (model A).Mt (thr A).sem E).Inf (U, τ, q) :=
  Proofs.Detached.finishWorkers ok kn gd hi

/-- The earlier test also requires absence from the thread table. -/
theorem DetachedBatches.stopping {X Y : Type} [Nominal A X] [Nominal A Y] {s : Finset A}
    {P : Set (X × Part A (Heap A) (thr A).Fml)} {c : X → (thr A).Tr (Y ⊕ X)}
    (ok : DetachedBatches s P c) : StoppingBatches s P c := by
  intro E _ D T i x p o q names mem st fit n
  obtain ⟨m, large, det⟩ := ok E D T i x p o q names mem st fit n
  exact ⟨m, large, fun V σ r y w path out a c b ht => (det V σ r y w path out a c b ht).2⟩

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (ph : Private h) (ends : Terminates J h)

include ve vt vu vh ph ends

/-- The one-way comparison uses the whole nondeterministic conversion.
Only the original round must satisfy the worker test. -/
theorem backward_of_stopping (le : Ordered J (t.ssubst (Labels.edge h)) (h.ssubst u))
    (ok : ∀ γ o, StoppingBatches (supp γ) (postD J γ o) (t.den γ)) :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) :=
  Proofs.Stopping.backward_of_stopping ve vt vu vh ph ends le ok

/-- Both directions of the square give equality on all five observations. -/
theorem simulation_of_stopping (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)
    (ok : ∀ γ o, StoppingBatches (supp γ) (postD J γ o) (t.den γ)) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J :=
  Proofs.Stopping.simulation_of_stopping ve vt vu vh ph ends sq ok

end SSA.LoopConversion.SilentTransfer
