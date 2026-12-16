module

public import Silmaril.SSA.ContextsComparison.Feedback.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqPoolHoles.Thms
import Silmaril.Proofs.SSA.ParallelAudit.Release.Exhale

/-! **Neel Krishnaswami**'s example in Threads §10.5. Use Silmaril's
typed fix-sim witness from ContextsComparison/Feedback. The two
denotations follow the computation in that topic's Ownership proof. -/

public section

namespace SSA.Pool.ReleaseProofs

open Nom Ref SSA.Std HeapInterference ContextsComparison.Feedback
open scoped ProdAlg

private theorem den_bottom (γ : (model ℕ).env ctx) :
    (CTm.app loop .unit).den γ = ⊥ := by
  let c : Unit → (thr ℕ).Tr (Unit ⊕ Unit) := fun x => Tree.ret (.inr x)
  change Tree.bind (Tree.dagger c ()) Tree.ret = _
  rw [Tree.bind_ret, Tree.dagger_silent (next := id) (fun _ => rfl)]

private theorem den_give (γ : (model ℕ).env ctx) :
    (CTm.app (give.ssubst loop) .unit).den γ =
      Tree.thrF (((model ℕ).exhale .unit ((Q.wk (A := .unit)).fam γ)).bind fun _ => ⊥) := by
  change (CTm.exhale .unit Q.wk (CTm.app loop .unit).wk).den γ = _
  rw [den_exhale, Tree.thrF_bind]
  congr 1
  funext x
  exact (den_bottom γ).trans Tree.thrF_bot.symm

theorem simulation_ctxEq :
    Fill.CtxEq (model ℕ).Mt (thr ℕ).sem (regTy empty (liftA (thr ℕ) Q)) ∅
      (regFill (CTm.app loop .unit)) (regFill (CTm.app (give.ssubst loop) .unit)) := by
  have valid : CValidReg empty (CTm.app (give.ssubst loop) .unit) (liftA (thr ℕ) Q) := by
    intro γ q h D hγ hq
    exact (OuterSoundness.standard give_loop_typed).1 γ () q h D
      (Finset.union_subset hγ (by rw [supp_punit]; exact Finset.empty_subset _)) hq
  exact ctxEq_exhale_bot .unit equivariant noInvent Heap.w1 localAct valid.has
    (fun _ γo => den_bottom γo.1) (fun _ γo => Q.wk.fam γo.1) (fun _ γo => den_give γo.1)

theorem simulation_not_equiv :
    ¬ Fill.Equiv (model ℕ).Mt (thr ℕ).sem (regTy empty (liftA (thr ℕ) Q)) ∅
      (regFill (CTm.app loop .unit)) (regFill (CTm.app (give.ssubst loop) .unit)) := by
  intro eq
  apply simulation_fails Fx.detNb
  intro γ e q h D he hq
  cases e
  have hγo : supp (𝔸 := ℕ) (γ, q.2) ⊆ D := by
    rw [supp_prod, Obs.supp_eq, Finset.union_empty]
    exact Finset.subset_union_left.trans he
  exact ⟨((OuterSoundness.standard (loop_typed (full Fx.detNb))).1 γ () q h D he hq).names equivariant Heap.w1
      (Finset.subset_union_left.trans he) hq,
    ((OuterSoundness.standard give_loop_typed).1 γ () q h D he hq).names equivariant Heap.w1
      (Finset.subset_union_left.trans he) hq,
    eq .unit (γ, q.2) D q.1 (Finset.empty_subset D) hγo hq h⟩

end SSA.Pool.ReleaseProofs
