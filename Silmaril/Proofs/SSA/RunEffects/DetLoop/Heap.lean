module

public import Silmaril.SSA.RunEffects.DetLoop.Heap.Defs

/-! Releasing just the standard heap, in Krishnaswami's typed SC machine. -/

public section

namespace SSA.RunEffects.DetLoop.Proofs

open Nom SepAlg Pool Designated.SC.Std
open scoped ProdAlg Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {D : Finset A} {w : Heap A}

theorem freeThenBot_support {ls : List A} (h : ls.toFinset ⊆ D) :
    Supports (↑D : Set A) (freeThenBot (X := X) ls) := by
  induction ls with
  | nil => exact fun π _ => Tree.smul_bot π
  | cons a ls ih =>
    rw [List.toFinset_cons, Finset.insert_subset_iff] at h
    have ha : supp (𝔸 := A) (freeA a) ⊆ D := by rw [supp_freeA]; exact Finset.singleton_subset_iff.mpr h.1
    have hs := Tree.supports_op ((supp_supports (freeA a)).mono (Finset.coe_subset.mpr ha))
    have hk : FunSupports (↑D : Set A) (fun _ : (model A).sig.R (freeA a) => freeThenBot (X := X) ls) :=
      fun π fix _ => ih h.2 π fix
    rw [freeThenBot, Tree.node_eq_bind]
    simpa only [Set.union_self] using Tree.supports_bind hs hk

private theorem free_step {a : A} (ha : a ∈ w.dom) :
    (model A).Mt.step (freeA a) w = some {Res.mk ∅ (PUnit.unit, w.erase a)} :=
  (mt_step SSA.Std.SEOpD16.free a w).trans ((SSA.Std.step_freeD16 a w).trans (ite_eq_left ha))

private theorem outcome {ls : List A} (uniq : ls.Nodup) (sub : ls.toFinset ⊆ w.dom) :
    ¬ (model A).Mt.Faults (freeThenBot (X := X) ls) w ∧
    (model A).Mt.Diverges (freeThenBot (X := X) ls) w ∧
    ∀ o, ¬ (model A).Mt.ExitsTo (freeThenBot (X := X) ls) w o := by
  induction ls generalizing w with
  | nil =>
    exact ⟨(model A).Mt.not_faults_bot, (model A).Mt.diverges_bot,
      fun _ ⟨_, _, _, e, _⟩ => (model A).Mt.not_exits_bot e⟩
  | cons a ls ih =>
    rw [List.toFinset_cons, Finset.insert_subset_iff] at sub
    rw [List.nodup_cons] at uniq
    have tail := ih (w := w.erase a) uniq.2 (by
      rw [Heap.erase_dom]
      exact fun i hi => Finset.mem_erase.mpr ⟨fun eq => uniq.1 (eq ▸ List.mem_toFinset.mp hi), sub.2 hi⟩)
    let k := fun _ : (model A).sig.R (freeA a) => freeThenBot (X := X) ls
    have hk : FunSupports (↑w.dom : Set A) k := fun π fix _ => freeThenBot_support sub.2 π fix
    have next {B b v} (e : (model A).Mt.Exits (Tree.op (freeA a)) w B b v) : v = w.erase a := by
      obtain ⟨O, step, mem, rest⟩ := Machine.exits_op_iff.mp e
      have st := Machine.step_op_iff.mpr ⟨O, b, step, mem, rest.1, rest.2.1, rest.2.2, rfl⟩
      exact (step_free_iff.mp st).2.2
    rw [freeThenBot, Tree.node_eq_bind]
    obtain ⟨safe, div | ⟨_, _, _, _, _, _, ex, _, endTail, _⟩⟩ :=
      Machine.OneOut.bind mt_equivariant mt_noInvent (Tree.supports_op (supp_supports (freeA a)))
        hk subset_rfl (Machine.oneOut_op (free_step sub.1)) (fun _ _ _ e _ => by
          rw [next e]
          exact ⟨tail.1, .inl tail.2⟩)
    · exact ⟨safe, div⟩
    · rw [next ex] at endTail
      exact (tail.2.2 _ ⟨_, _, _, endTail, rfl⟩).elim

theorem clearHeap_det (w : Heap A) : (model A).Mt.Det (clearHeap (X := X) w) {w} := by
  intro h e g v hj
  have eq := Set.mem_singleton_iff.mp e
  subst h
  have sub : w.dom.toList.toFinset ⊆ v.dom := by
    rw [Finset.toList_toFinset, Heap.join_dom hj]
    exact Finset.subset_union_left
  obtain ⟨safe, div⟩ := outcome (X := X) w.dom.nodup_toList sub
  exact ⟨safe, Or.inl div⟩

theorem clearHeap_diverges (w : Heap A) : (model A).Mt.Diverges (clearHeap (X := X) w) w :=
  (outcome w.dom.nodup_toList (by rw [Finset.toList_toFinset])).2.1

variable {F : Type} [Nominal A F] {sem : F → Set (Part A (Heap A) F)}
  {E : Pool.Env A (Heap A) F X} [MulAction (FinPerm A) E.Q]
  {q : E.Q} {T : Tbl A (Heap A) F} {t : A} {o : Option F} {k : Tok A F}

private theorem free_reach {ls : List A} (uniq : ls.Nodup) (all : ls.toFinset = w.dom)
    (known : Known E D (Cfg.one T t (freeThenBot ls).thrF (w, k) o) q)
    (fit : Fits sem (Cfg.one T t (freeThenBot (X := X) ls).thrF (w, k) o) (E.part q)) :
    (sys (model A).Mt sem E).Reach
      (D, Cfg.one T t (freeThenBot ls).thrF (w, k) o, q)
      (D, Cfg.one T t ⊥ (emp, k) o, q) := by
  induction ls generalizing w with
  | nil =>
    have e : w = emp := Heap.ext_val (funext fun i => by
      change w.val i = none
      apply Classical.byContradiction
      intro h
      have := (w.hdom i).mpr h
      simp [← all] at this)
    rw [e, freeThenBot, Tree.thrF_bot]
    exact .refl _
  | cons a ls ih =>
    rw [List.toFinset_cons] at all
    rw [List.nodup_cons] at uniq
    have ha : a ∈ w.dom := all ▸ Finset.mem_insert_self _ _
    have rest : ls.toFinset = (w.erase a).dom := by
      rw [Heap.erase_dom, ← all, Finset.erase_insert (fun h => uniq.1 (List.mem_toFinset.mp h))]
    let σ := Cfg.one T t (freeThenBot (X := X) (a :: ls)).thrF (w, k) o
    let τ := Cfg.one T t (freeThenBot (X := X) ls).thrF (w.erase a, k) o
    obtain ⟨z, hz⟩ := fit
    have entry : σ.pool.val t = some ((freeThenBot (X := X) (a :: ls)).thrF, (w, k)) :=
      FMap.val_single_self _ _
    obtain ⟨g, hg, hj⟩ := hz.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some entry))
    rw [Cfg.part_thr_of entry] at hj
    have whole : a ∈ z.1.dom := by rw [Heap.join_dom hj.1]; exact Finset.mem_union_left _ ha
    have act : (model A).Mt.ActStep (freeA a) z.1 ∅ PUnit.unit (z.1.erase a) :=
      ⟨_, free_step whole, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    let N := supp (𝔸 := A) z.1 ∪ supp (𝔸 := A) (PUnit.unit, z.1.erase a)
    have names : supp (𝔸 := A) z.1 ⊆ D := known.supp_whole hz
    have sub : N ⊆ D := by
      refine Finset.union_subset names ?_
      rw [supp_prod, SSA.Std.supp_punit, Finset.empty_union]
      exact (Heap.supp_erase_subset _ _).trans names
    have step : Step (model A).Mt sem σ (E.part q) t ∅ N τ := by
      rw [freeThenBot, Tree.thrF_node] at entry
      have h := Step.base (sem := sem) entry hg hj act (Heap.join_erase hj.1 ha)
      have eq : σ.setThr t (freeThenBot ls).thrF (w.erase a, k) = τ := by
        simp [σ, τ, Cfg.one, Cfg.setThr, fmap_single_insert]
      rwa [eq] at h
    have es : (sys (model A).Mt sem E).step (D, σ, q) (D, τ, q) := by
      have e := EStep.mk (D := D) hz step (Finset.disjoint_empty_left _)
      rwa [Finset.union_eq_left.mpr sub, Finset.union_eq_left.mpr names] at e
    have path := Sys.Reach.step es
    exact path.trans (ih uniq.2 rest (Known.reach Heap.w1 path known) (step.fits ⟨z, hz⟩))

theorem clearHeap_reach
    (known : Known E D (Cfg.one T t (clearHeap w).thrF (w, k) o) q)
    (fit : Fits sem (Cfg.one T t (clearHeap (X := X) w).thrF (w, k) o) (E.part q)) :
    (sys (model A).Mt sem E).Reach
      (D, Cfg.one T t (clearHeap w).thrF (w, k) o, q)
      (D, Cfg.one T t ⊥ (emp, k) o, q) :=
  free_reach w.dom.nodup_toList w.dom.toList_toFinset known fit

end SSA.RunEffects.DetLoop.Proofs
