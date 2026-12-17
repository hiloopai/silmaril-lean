module

public import Silmaril.SSA.RunEffects.DetLoop.Model
public import Silmaril.SSA.RunEffects.DetLoop.Heap
public import Silmaril.SSA.RunEffects.DetSeq.Thms

/-! Independent discharge of Neel Krishnaswami's feedback hypothesis
for the full designated SC heap machine. -/

public section

namespace SSA.RunEffects.DetLoop.Proofs

open Nom Designated.Ref Designated.SC.Std
open scoped ProdAlg

theorem standard {A : Type} [DecidableEq A] [Infinite A] : SSA.SC.DetLoop (thr A) := by
  apply of_release Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    mt_equivariant mt_noInvent mt_not_blocked DetSeq.standard
  intro Y _ D p hp
  let ls := p.1.dom.toList
  have nd : ls.Nodup := Finset.nodup_toList _
  have dom : ls.toFinset = p.1.dom := Finset.toList_toFinset _
  have sub : ls.toFinset ⊆ D := by
    rw [dom]
    exact (Heap.dom_subset_supp p.1).trans (Machine.supp_fst_sub hp)
  exact ⟨freeThenBot Y ls, freeThenBot_supported sub, freeThenBot_det nd dom.subset,
    freeThenBot_no_exit ls _, freeThenBot_releases nd dom⟩

end SSA.RunEffects.DetLoop.Proofs
