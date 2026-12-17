module

public import Silmaril.SSA.RunEffects.DetLoop.Defs
public import Silmaril.SSA.Refinement.DeterministicPools.Thms

/-! Independent finite disposal program for Neel Krishnaswami's designated
SC heap. The designated machine needs only ordinary free, never exhale. -/

public section

namespace SSA.RunEffects.DetLoop.Proofs

open Nom SepAlg Pool Designated.SC.Std
open scoped ProdAlg

variable {A F Y : Type} [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A Y]
  {sem : F → Set (Part A (Heap A) F)} {D : Finset A} {p : Part A (Heap A) F}
  {l : A} {ls : List A} {w : Heap A}

theorem freeThenBot_supported (h : ls.toFinset ⊆ D) :
    Supports (↑D : Set A) (freeThenBot Y ls) := by
  induction ls with
  | nil => exact fun π _ => Tree.smul_bot π
  | cons l ls ih =>
    rw [List.toFinset_cons, Finset.insert_subset_iff] at h
    have sub : supp (𝔸 := A) (freeA l) ⊆ D := by rw [supp_freeA]; exact Finset.singleton_subset_iff.mpr h.1
    exact Tree.supports_node_const ((supp_supports _).mono sub) (ih h.2)

theorem freeThenBot_no_exit (ls : List A) (w : Heap A) (B : Finset A) (y : Y) (w' : Heap A) :
    ¬ (model A).Mt.Exits (freeThenBot Y ls) w B y w' := by
  induction ls generalizing w B with
  | nil => exact (model A).Mt.not_exits_bot
  | cons l ls ih =>
    intro ex
    obtain ⟨_, _, _, _, st, ex', _⟩ := Machine.exits_node ex
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := st.node_inv
    exact ih _ _ ex'

private theorem free_step (hl : l ∈ w.dom) :
    (model A).Mt.step (freeA l) w = some {Res.mk ∅ (PUnit.unit, w.erase l)} := by
  exact (mt_step .free l w).trans ((SSA.Std.step_freeD16 l w).trans (ite_eq_left hl))

private theorem runs (nodup : ls.Nodup) (owned : ls.toFinset ⊆ w.dom) :
    ¬ (model A).Mt.Faults (freeThenBot Y ls) w ∧ (model A).Mt.Diverges (freeThenBot Y ls) w := by
  induction ls generalizing w with
  | nil => exact ⟨(model A).Mt.not_faults_bot, (model A).Mt.diverges_bot⟩
  | cons l ls ih =>
    rw [List.toFinset_cons, Finset.insert_subset_iff] at owned
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nodup
    have sub : ls.toFinset ⊆ (w.erase l).dom := by
      rw [Heap.erase_dom]
      exact fun _ hit => Finset.mem_erase.mpr ⟨fun e => fresh (e ▸ List.mem_toFinset.mp hit), owned.2 hit⟩
    obtain ⟨nf, dv⟩ := ih nd sub
    have eq := free_step owned.1
    constructor
    · intro fault
      rcases Machine.faults_node fault with bad | ⟨_, _, _, step, bad⟩
      · exact Option.some_ne_none _ (eq.symm.trans bad)
      · obtain ⟨_, _, e, mem, _, _, _, rfl⟩ := step.node_inv
        rw [Option.some.inj (e.symm.trans eq)] at mem
        have same := congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty (Set.mem_singleton_iff.mp mem)).1
        dsimp only at same
        exact nf (same ▸ bad)
    · have sup := freeThenBot_supported (Y := Y) (ls := l :: ls) subset_rfl
      exact Machine.Diverges.step (Machine.Step.node_empty sup eq (Set.mem_singleton _)) dv

theorem freeThenBot_det (nd : ls.Nodup) (owned : ls.toFinset ⊆ w.dom) :
    (model A).Mt.Det (freeThenBot Y ls) {w} := by
  rintro _ rfl g v hj
  have sub : ls.toFinset ⊆ v.dom := by rw [Heap.join_dom hj]; exact owned.trans Finset.subset_union_left
  obtain ⟨nf, dv⟩ := runs (Y := Y) nd sub
  refine ⟨nf, .inl ⟨dv, ?_⟩⟩
  rintro _ ⟨B, y, h, ex, _⟩
  exact freeThenBot_no_exit ls v B y h ex

private theorem pool_free {E : Pool.Env A (Heap A) F Y} [MulAction (FinPerm A) E.Q]
    {T : Tbl A (Heap A) F} {t : A} {o : Option F} {q : E.Q}
    (own : l ∈ p.1.dom) (kn : Known E D (Cfg.one T t (freeThenBot Y (l :: ls)).thrF p o) q)
    (fit : Fits sem (Cfg.one T t (freeThenBot Y (l :: ls)).thrF p o) (E.part q)) :
    (sys (model A).Mt sem E).step (D, Cfg.one T t (freeThenBot Y (l :: ls)).thrF p o, q)
      (D, Cfg.one T t (freeThenBot Y ls).thrF (p.1.erase l, p.2) o, q) := by
  obtain ⟨z, hf⟩ := fit
  have sub := kn.supp_whole hf
  rw [freeThenBot, Tree.thrF_node] at hf ⊢
  obtain ⟨_, hole, _⟩ := hf.hole (FMap.val_single_self ..)
  obtain ⟨g, big, _⟩ := hole.hole_frame (Finset.mem_singleton_self t)
  have hj := hf.thr_join (FMap.val_single_self ..) big
  have eq := free_step (w := z.1) (by rw [Heap.join_dom hj.1]; exact Finset.mem_union_left _ own)
  have act : (model A).Mt.ActStep (freeA l) z.1 ∅ PUnit.unit (z.1.erase l) :=
    ⟨_, eq, Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  have st := Step.base (sem := sem) (FMap.val_single_self ..) big hj act (Heap.join_erase hj.1 own)
  rw [Cfg.one_setThr'] at st
  have mv := EStep.mk (part := E.part) (D := D) hf st (Finset.disjoint_empty_left _)
  have names : supp (𝔸 := A) (PUnit.unit, z.1.erase l) ⊆ D := by
    rw [supp_prod, SSA.Std.supp_punit, Finset.empty_union]
    exact (Heap.supp_erase_subset z.1 l).trans sub
  change EStep (model A).Mt sem E.part _
    (D ∪ (supp z.1 ∪ supp (𝔸 := A) (PUnit.unit, z.1.erase l)) ∪ supp z.1, _, _) at mv
  rw [Finset.union_eq_left.mpr (Finset.union_subset sub names), Finset.union_eq_left.mpr sub] at mv
  exact mv

theorem freeThenBot_releases (nd : ls.Nodup) (eq : ls.toFinset = p.1.dom) :
    Releases (model A).Mt sem D p (freeThenBot Y ls) := by
  induction ls generalizing p with
  | nil =>
    have h : p.1 = emp := Heap.ext_val (funext fun a =>
      Heap.val_eq_none (by rw [← eq]; simp))
    intro E _ K T t o q _ _ _
    rw [freeThenBot, Tree.thrF_bot, ← h]
    exact .refl
  | cons l ls ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp nd
    have own : l ∈ p.1.dom := by rw [← eq]; simp
    have sub : ls.toFinset = (p.1.erase l).dom := by simp [Heap.erase_dom, ← eq, fresh]
    intro E _ K T t o q incl kn fit
    have st := pool_free own kn fit
    have kn' := Known.step Heap.w1 kn st
    have fit' := (Refinement.DeterministicPools.reached_base fit (.step st)).1
    exact Relation.ReflTransGen.head st (ih (p := (p.1.erase l, p.2)) nodup sub E K T t o q incl kn' fit')

end SSA.RunEffects.DetLoop.Proofs
