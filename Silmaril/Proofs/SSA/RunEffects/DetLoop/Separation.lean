module

public import Silmaril.SSA.RunEffects.DetLoop.Heap
public import Silmaril.SSA.Refinement.DivergentChoice.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms

/-!
The observer of Silmaril's DivergentChoice example claims the entire
original heap. It separates the release program from plain bottom in
Neel Krishnaswami's order, even with extra reserved names.
-/

public section

namespace SSA.RunEffects.DetLoop.Proofs

open Nom SepAlg Pool Designated.SC.Std Refinement.DivergentChoice
open scoped ProdAlg

variable {A F Y : Type} [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A Y]
  {sem : F → Set (Part A (Heap A) F)} {D : Finset A} {ls : List A} {w : Heap A}

private instance (w : Heap A) : MulAction (FinPerm A) (demand w).Q where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem named (hp : supp w ⊆ D) : (demand w).Named D := by
  constructor
  · intro π fixed b
    cases b
    · exact (NomSepAlg.smul_emp π).symm
    · exact (smul_eq_of_fixes_supp fun i h => fixed i (hp h)).symm
  · rintro π _ _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, Finset.map_empty _, rfl, rfl⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ => rfl

theorem freeThenBot_not_below_bot (nd : ls.Nodup) (all : ls.toFinset = w.dom) (live : w.dom.Nonempty) :
    ¬ ShowsLeS (model A).Mt sem (fun _ => ∅) D (freeThenBot Y ls).thrF ⊥ (w, emp) := by
  intro le
  obtain ⟨t, ht⟩ := live
  let K := D ∪ supp w
  let E := (demand w).pool F Y
  let p : Part A (Heap A) F := (w, emp)
  let b := freeThenBot Y ls
  have hw : supp w ⊆ K := Finset.subset_union_right
  have st : Start E K Tbl.nil t p none false := start_pool (named hw) (hw (Heap.dom_subset_supp w ht))
    hw (fun _ eq => nomatch eq) (fun _ _ => rfl)
  have fit : Fits sem (Cfg.one Tbl.nil t b.thrF p none) (E.part false) := ⟨_, fitsAt_one (join_emp w)⟩
  have keys : ls.toFinset ⊆ K := by rw [all]; exact (Heap.dom_subset_supp w).trans hw
  have kn := st.known (Tree.thrF_supports (Fml := F) (freeThenBot_supported (Y := Y) keys))
  have pre := (freeThenBot_releases (p := p) nd all E K Tbl.nil t none false subset_rfl kn fit).reach
  let hole : Cfg A (model A).sig (Heap A) F Y := Cfg.one Tbl.nil t ⊥ (emp, emp) none
  have claim : E.move false ∅ ∅ .quiet true true := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨z, before⟩ := fits_reach pre fit
  have after : Fits sem hole (E.part true) := ⟨_, fitsAt_one (join_comm (join_emp w))⟩
  have mv : (sys (model A).Mt sem E).move (K, hole, false) true (K ∪ ∅ ∪ supp z.1, hole, true) :=
    .mk before claim (.quiet rfl) after (Finset.disjoint_empty_left _)
  obtain ⟨_, σ, path⟩ := le.covers E K false t Tbl.nil none Finset.subset_union_left st
    (stopOk_empty none) fit true ⟨_, _, pre.trans (.move mv)⟩
  have hit := reach_keeps_bot (t := t) (p := p) path (FMap.val_single_self ..)
  obtain ⟨_, hf⟩ := fits_reach path (fits_one_iff.mp fit)
  obtain ⟨g, rest, hj⟩ := hf.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hit))
  rw [Cfg.part_thr_of hit] at hj
  obtain ⟨_, _, hg⟩ := rest.take (i := .env) (by simp)
  have room : t ∈ g.1.dom := by rw [Heap.join_dom hg.1]; exact Finset.mem_union_left _ ht
  exact Finset.disjoint_left.mp (Heap.join_iff.mp hj.1).1 ht room

end SSA.RunEffects.DetLoop.Proofs
