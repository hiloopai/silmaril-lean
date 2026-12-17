module

public import Silmaril.SSA.RAOpenRuns.Returns.Defs
public import Silmaril.SSA.RAOpenRuns.Order.Thms

/-! View growth and return posts for Neel Krishnaswami's non-atomic machines. -/

public section

namespace SSA.RAOpenRuns.Proofs

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A W Mem F X : Type} {S : ActSig.{0}}
  {σ σ' : Cfg A S W F X} {h h' : History A Mem} {V : RA.View A}

private theorem retain (hv : ViewBound V σ h)
    (hs : σ'.pool.dom ⊆ σ.pool.dom) (ho : σ'.out.dom ⊆ σ.out.dom)
    (ht : ∀ i ∈ σ'.pool.dom, h.view (.thr i) ≤ h'.view (.thr i))
    (hu : ∀ i ∈ σ'.out.dom, h.view (.out i) = h'.view (.out i)) :
    ViewBound V σ' h' :=
  ⟨fun i hi => (hv.live i (hs hi)).trans (ht i hi), fun i hi => hu i hi ▸ hv.out i (ho hi)⟩

variable [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {sem : F → Set (Part A W F)} {t a : A} {r : Transfer A} {g g' : Part A W F}

private theorem bound_observer (hv : ViewBound V σ h) {l : MvLbl A W F X}
    (hm : Move sem σ g l σ' g') (hr : observerRoute σ l = some r) :
    ViewBound V σ' (h.sync r) := by
  cases hm with
  | quiet => cases hr
  | @node _ l =>
    refine retain hv (Finset.Subset.refl _) (Finset.Subset.refl _) ?_ ?_
    all_goals
      intro i _
      cases l <;> simp [observerRoute, tableRoute] at hr <;> subst r <;>
        simp [History.sync, Transfer.apply]
      split_ifs <;> simp
  | @cont _ t =>
    cases hr
    refine retain hv (Finset.Subset.refl _) ?_ ?_ ?_
    · simp [Cfg.dropOut, Cfg.dropTok, Finset.erase_subset]
    · intro i _; simp [History.sync, Transfer.apply]
    · intro i hi
      simp [Cfg.dropOut, Cfg.dropTok] at hi
      simp [History.sync, Transfer.apply, hi.1]

variable [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {B N : Finset A}

/-- A fork copies a live view and a return saves it. A detached stop
can clear a view, but only after removing that worker. -/
private theorem bound_sync (hv : ViewBound V σ h) (st : Step M sem σ g t B N σ')
    (hn : B = ∅ ∨ B = {a}) (hr : threadRoute σ t a = some r) :
    ViewBound V σ' (h.sync r) := by
  cases st with
  | base hp _ _ _ _ => simp [threadRoute, hp, Tree.elim_node] at hr
  | join hp _ | acquire hp _ | destroy hp _ | release hp _ | newlock hp _ | detach hp _ =>
    simp [threadRoute, hp, Tree.elim_node] at hr
    subst r
    refine retain hv ?_ (Finset.Subset.refl _) ?_ ?_
    · simp [Cfg.setThr, Cfg.withTbl, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hp)]
    · intro i _
      by_cases he : i = t <;> simp [History.sync, Transfer.apply, he, RA.View.le_sup_left]
    · intro i _; simp [History.sync, Transfer.apply]
  | fork hp _ _ _ _ _ _ _ _ =>
    simp at hn
    obtain rfl := hn.symm
    simp [threadRoute, hp, Tree.elim_node] at hr
    subst r
    have ht := FMap.mem_dom_of_eq_some hp
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_cases he : i = a
      · simpa [History.sync, Transfer.apply, he] using hv.live t ht
      · simp [Cfg.setThr, Cfg.withTbl, Cfg.setTok, he] at hi
        simpa [History.sync, Transfer.apply, he] using hv.live i (hi.elim (fun e => e ▸ ht) id)
    · simpa [History.sync, Transfer.apply] using hv.out i hi
  | stop hp _ he _ | stopRest hp _ _ he _ =>
    simp [threadRoute, hp, Tree.elim_node, he] at hr
    subst r
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, Cfg.setRest] at hi
      simpa [History.sync, Transfer.apply, hi.1] using hv.live i hi.2
    · simpa [History.sync, Transfer.apply] using hv.out i hi
  | ret hp =>
    simp [threadRoute, hp, Tree.elim_ret] at hr
    subst r
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp [Cfg.dropThr, Cfg.putOut] at hi
      simpa [History.sync, Transfer.apply] using hv.live i hi.2
    · by_cases he : i = t
      · simpa [History.sync, Transfer.apply, he] using hv.live t (FMap.mem_dom_of_eq_some hp)
      · simp [Cfg.dropThr, Cfg.putOut, he] at hi
        simpa [History.sync, Transfer.apply, he] using hv.out i hi

variable [∀ k, Nominal A (S.Arg k)] [NomSepAlg A Mem]
  {R : Over M Mem} {E : Pool.Env A W F X} {C : Plan S E} {u v : State S E Mem}

private theorem bound_turn (hv : ViewBound V u.1.2.1 u.2) (st : Turn R sem E u v) :
    ViewBound V v.1.2.1 v.2 := by
  cases st with
  | sync _ st _ hn hr => exact bound_sync hv st hn hr
  | @act D B σ q t p e z p' h h' k a b κ _ hp _ _ _ _ hx _ =>
    obtain ⟨_, _, act, rfl⟩ := hx
    refine retain hv ?_ (Finset.Subset.refl _) ?_ ?_
    · simp [Cfg.setThr, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hp)]
    · intro i _
      by_cases he : i = t
      · simpa [History.update, he] using (R.act_erase _ _ _ _ _ _ _ _ act).2
      · simp [History.update, he]
    · intro i _; simp [History.update]

private theorem bound_visit {b : Bool} (hv : ViewBound V u.1.2.1 u.2) (st : Visit R sem E C u b v) :
    ViewBound V v.1.2.1 v.2 := by
  cases st with
  | sync _ _ hm _ _ hr => exact bound_observer hv hm hr
  | @quiet _ _ _ _ q q' _ _ _ h h' _ _ _ _ _ hx _ =>
    have same (i : Slot A) (hi : i ≠ .env) : h'.view i = h.view i := by
      cases cmd : C q q' <;> rw [cmd] at hx
      · rcases hx with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ <;> simp [History.update, hi]
      · obtain ⟨_, _, _, rfl⟩ := hx
        simp [History.update, hi]
    exact ⟨fun i hi => (same (.thr i) (by simp)).symm ▸ hv.live i hi,
      fun i hi => (same (.out i) (by simp)).symm ▸ hv.out i hi⟩

theorem bound_reach (hv : ViewBound V u.1.2.1 u.2) (run : (system R sem E C).Reach u v) :
    ViewBound V v.1.2.1 v.2 := by
  induction run with
  | refl => exact hv
  | tail _ st ih =>
    rcases st with ht | ⟨_, ho⟩
    · exact bound_turn ih ht
    · exact bound_visit ih ho

variable {T : Tbl A W F} {p p' : Part A W F} {o : Option F} {c : Tree (thrSigF A F S).R X}
  {D D' s : Finset A} {q q' : E.Q} {i : A} {x : X} [Nominal A X] [MulAction (FinPerm A) E.Q]
  {Sp : Finset A → Set (Part A W F)} {Post : Finset A → Set (X × Part A W F)}

theorem outbox_post (hc : Compatible M E C) (hv : ValidRuns M sem Post Sp s c p) (hd : s ⊆ D)
    (hk : Start E D T t p o q) (hs : StopOk sem Sp o) (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hu : Current R D (Cfg.one T t c p o) (E.part q) h)
    (run : (system R sem E C).Reach ((D, Cfg.one T t c p o, q), h) ((D', σ, q'), h'))
    (ho : σ.out.val i = some (x, p')) :
    i = t ∧ (x, p') ∈ Post D' ∧ h.view (.thr t) ≤ h'.view (.out i) ∧
      R.CurAt (h'.view (.out i)) p'.1 h'.mem := by
  have hr := start hv hd hk hs hf hu
  have sc := (reach_iff hc hr).mp ⟨_, run⟩
  obtain ⟨hi, post⟩ := (hv.runs E D q t T o hd hk hs hf _ _ _ sc).out i x p' ho
  have init : ViewBound (h.view (.thr t)) (Cfg.one T t c p o) h :=
    ⟨by simp [Cfg.one], by simp [Cfg.one]⟩
  have cur := (ready_reach hc hr run).current.cur (.out i)
  rw [owned, Cfg.part_out_of ho] at cur
  exact ⟨hi, post, (bound_reach init run).out i (FMap.mem_dom_of_eq_some ho), cur⟩

end SSA.RAOpenRuns.Proofs
