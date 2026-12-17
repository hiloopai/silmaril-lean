module

import Silmaril.SSA.KrishnaswamiClosedRuns.Std.DetConv.Thms
import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Thms
import Silmaril.SSA.RunEffects.DetLoop.Separation

/-! A total upper thread and a counterexample when divergence is allowed. -/

namespace SSA.DetConvClient

open Nom SepAlg Designated.Ref Designated.SC.Std
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {D : Finset A} {c d : (thr A).Tr X} {p : Part A (Heap A) (thr A).Fml}

-- Krishnaswami's total-mode safety supplies exactly the initial-pool premise.
example {lvl : (thr A).Fml → ℕ} {Q : PostT A (Heap A) (thr A).Fml X}
    {Sp : PostP A (Heap A) (thr A).Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hp : supp p ⊆ D) (le : Pool.LeRet (model A).Mt (thr A).sem D c d p)
    (hd : V4b3f8f5b.SC.Pool.DetR (model A).Mt (thr A).sem D d p)
    (ht : (model A).Mt.SafeDTotRev True (thr A).sem lvl Q Sp D d p m O) :
    Pool.EquivRet (model A).Mt (thr A).sem D c d p :=
  ⟨le, V4b3f8f5b.SC.Pool.DetConv.standard hp le hd
    (fun _ _ T t o q sub => ht.not_div sub T t o q)⟩

open RunEffects.DetLoop

-- Even on a fully reserved heap, bottom is strictly below a deterministic
-- tree that frees every owned cell before diverging.
example (w : Heap A) (ls : List A) (nd : ls.Nodup) (all : ls.toFinset = w.dom)
    (live : w.dom.Nonempty) :
    let p : Part A (Heap A) (thr A).Fml := (w, emp)
    let D := ls.toFinset ∪ supp p
    let d : (thr A).Tr X := (freeThenBot X ls).thrF
    supp p ⊆ D ∧ Pool.LeRet (model A).Mt (thr A).sem D ⊥ d p ∧
      V4b3f8f5b.SC.Pool.DetR (model A).Mt (thr A).sem D d p ∧
      ¬ Pool.LeRet (model A).Mt (thr A).sem D d ⊥ p := by
  intro p D d
  have hm := Model.mt_persAct (I := model A) SSA.Std.localActD16 Heap.w1
  have hb : Supports (↑D : Set A) (freeThenBot X ls) :=
    freeThenBot_supported Finset.subset_union_left
  have det := freeThenBot_det (Y := X) nd all.subset
  have hv := RunEffects.DetSeq.valid_base (p := p) Heap.w1 hm (thr A).sem_smul hb det
  refine ⟨Finset.subset_union_right, ?_, .thr _ subset_rfl hb det (.refl hv),
    fun rev => freeThenBot_not_below_bot nd all live rev.shows⟩
  rw [← Tree.thrF_bot]
  refine nonexit_le Heap.w1 (Machine.Acts.mono (fun a _ => hm a) (Machine.acts_true _))
    mt_not_blocked ?_ hv (model A).Mt.not_faults_bot
    (fun _ _ _ => (model A).Mt.not_exits_bot) (freeThenBot_releases nd all)
  rw [Tree.thrF_bot]
  exact .bot _ _ _ _

end SSA.DetConvClient
