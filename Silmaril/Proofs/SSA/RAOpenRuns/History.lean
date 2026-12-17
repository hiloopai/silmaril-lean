module

public import Silmaril.SSA.RAOpenRuns.History.Defs

/-! Currency through synchronization and framed memory updates in Neel Krishnaswami’s RA model. -/

public section

namespace SSA.RAOpenRuns.Proofs

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A W Mem F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] [Nominal A X] {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {R : Over M Mem} {D D' B : Finset A} {σ σ' : Cfg A S W F X}
  {g g' z z' : Part A W F} {h h' : History A Mem} {i : Slot A} {r : Transfer A}

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem sub {w : W} (b : BigJoin (owned σ g) σ.slots w) (i : Slot A) :
    Sub (owned σ g i) w := by
  obtain ⟨_, _, j⟩ := b.take' (outside (g := g) (i := i))
  exact .of_join_left j

omit [Nominal A X] in
theorem initial (R : Over M Mem) (hz : BigJoin (σ.part g) σ.slots z) (hs : supp z.1 ⊆ D) :
    Current R D σ g (History.init R z.1) := by
  have whole : BigJoin (owned σ g) σ.slots (R.erase (R.lift z.1)) := by
    rw [R.erase_lift]
    exact product hz
  exact ⟨whole, fun i => Over.curAt_of_whole (R.cur_lift _) (sub whole i),
    (R.supp_lift _).subset.trans hs, fun _ => (R.supp_vlift _).trans hs⟩

omit [Nominal A X] in
theorem sync_current (hc : Current R D σ g h) (hd : D ⊆ D') (hm : r.Moves (owned σ g) (owned σ' g'))
    (hz : BigJoin (σ.part g) σ.slots z) (hz' : BigJoin (σ'.part g') σ'.slots z') :
    Current R D' σ' g' (h.sync r) := by
  have w : BigJoin (owned σ' g') σ'.slots (R.erase h.mem) := by
    rw [hc.whole.func (product hz), conserved hm hz hz']
    exact product hz'
  refine ⟨w, ?_, hc.memory.trans hd, ?_⟩
  · intro k
    change R.CurAt (r.apply h.view k) (owned σ' g' k) h.mem
    cases r with
    | keep => rw [← hm]; exact hc.cur k
    | publish i j =>
      obtain ⟨hn, _, hj, eq⟩ := hm
      by_cases hkj : k = j
      · subst k
        rw [Transfer.apply, Function.update_self]
        exact (hc.cur i).sub (.of_join_left hj)
      · rw [Transfer.apply, Function.update_of_ne hkj]
        by_cases hki : k = i
        · subst k
          exact (hc.cur i).sub (.of_join_right hj)
        · rw [eq k hki hkj]; exact hc.cur k
    | collect i j =>
      obtain ⟨hn, hem, hj, eq⟩ := hm
      by_cases hkj : k = j
      · subst k
        rw [Transfer.apply, Function.update_self]
        exact ((hc.cur j).mono (RA.View.le_sup_left _ _)).join
          ((hc.cur i).mono (RA.View.le_sup_right _ _)) hj (sub w j)
      · rw [Transfer.apply, Function.update_of_ne hkj]
        by_cases hki : k = i
        · subst k
          rw [hem]
          exact Over.curAt_emp _ _
        · rw [Function.update_of_ne hki, eq k hki hkj]; exact hc.cur k
  · intro k
    change supp (r.apply h.view k) ⊆ D'
    cases r with
    | keep => exact (hc.views k).trans hd
    | publish i j =>
      simp only [Transfer.apply]
      by_cases hj : k = j
      · subst k; rw [Function.update_self]; exact (hc.views i).trans hd
      · rw [Function.update_of_ne hj]; exact (hc.views k).trans hd
    | collect i j =>
      simp only [Transfer.apply]
      by_cases hj : k = j
      · subst k
        rw [Function.update_self]
        exact (RA.View.supp_sup_subset _ _).trans ((Finset.union_subset (hc.views j) (hc.views i)).trans hd)
      · rw [Function.update_of_ne hj]
        by_cases hi : k = i
        · subst k; rw [Function.update_self, RA.View.supp_zero]; exact Finset.empty_subset _
        · rw [Function.update_of_ne hi]; exact (hc.views k).trans hd

variable {cmd : Command S} {p p' f w' : W}

theorem execute_exists (hc : R.CurAt (h.view i) p h.mem)
    (hv : supp (h.view i) ⊆ D) (hm : supp h.mem ⊆ D) (hb : Disjoint B D)
    (hj : Join p f (R.erase h.mem)) (hj' : Join p' f w')
    (ha : cmd.Allowed M D D' B p (R.erase h.mem) w') :
    ∃ h', Executes R i h p p' B cmd h' ∧ R.erase h'.mem = w' := by
  obtain ⟨u, v, hu, eu, ev⟩ := R.erase_split hj
  cases cmd with
  | exchange =>
    by_cases he : p = p'
    · exact ⟨h, .inl ⟨he, rfl⟩, join_func (he ▸ hj) hj'⟩
    · have j : Join (R.erase (R.lift p')) (R.erase v) w' := by rwa [R.erase_lift, ev]
      obtain ⟨m', j', e⟩ := R.join_of_erase j
      exact ⟨_, .inr ⟨he, u, v, m', hu, eu, j', rfl⟩, e⟩
  | act k a b =>
    have hn := R.act_safe k a ((eu.symm ▸ hc).cur (.of_join_left hu)) hu (eu.symm ▸ ha.2.2.1)
    obtain ⟨V', m', step, e⟩ := R.act_lift k a _ _ hn B b _ ha.2.2.2
      (hb.mono_right ha.1) (hb.mono_right hv) (hb.mono_right hm)
    exact ⟨_, ⟨V', m', step, rfl⟩, e⟩

omit [Nominal A X] in
theorem execute_current (hc : Current R D σ g h) (hd : D ⊆ D')
    (hi : i ∈ σ.slots) (hs : σ'.slots = σ.slots)
    (he : owned σ' g' = Function.update (owned σ g) i p')
    (hf : BigJoin (owned σ g) (σ.slots.erase i) f)
    (hj : Join (owned σ g i) f (R.erase h.mem)) (hj' : Join p' f (R.erase h'.mem))
    (hp' : supp p' ⊆ D')
    (ha : cmd.Allowed M D D' B (owned σ g i) (R.erase h.mem) (R.erase h'.mem))
    (hx : Executes R i h (owned σ g i) p' B cmd h') : Current R D' σ' g' h' := by
  have whole : BigJoin (owned σ' g') σ'.slots (R.erase h'.mem) := by
    rw [hs, he]
    exact BigJoin.replace hi hf hj'
  have substPart (u v u' : Mem) (V : RA.View A) (m' : Mem)
      (eq : h' = h.update i m' V) (ju : Join u v h.mem) (ev : R.erase v = f)
      (ju' : Join u' v m') (eu' : R.erase u' = p') (cu' : R.Cur V u')
      (nu' : supp u' ⊆ D') (nv : supp V ⊆ D') : Current R D' σ' g' h' := by
    subst h'
    refine ⟨whole, ?_, ?_, ?_⟩
    · intro k
      simp only [History.update, he]
      by_cases hk : k = i
      · subst k
        rw [Function.update_self, Function.update_self, ← eu']
        exact Over.curAt_of_cur (.of_join_left ju') cu'
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
        obtain ⟨_, _, jk⟩ := hf.take' (i := k)
          (fun hn => outside (fun hk' => hn (Finset.mem_erase.mpr ⟨hk, hk'⟩)))
        exact (hc.cur k).frame ju (ev.symm ▸ Sub.of_join_left jk) ju'
    · change supp m' ⊆ D'
      rw [R.w1 _ _ _ ju']
      refine Finset.union_subset nu' ?_
      have hn := hc.memory.trans hd
      rw [R.w1 _ _ _ ju] at hn
      exact Finset.subset_union_right.trans hn
    · intro k
      change supp (Function.update h.view i V k) ⊆ D'
      by_cases hk : k = i
      · subst k; rwa [Function.update_self]
      · rw [Function.update_of_ne hk]; exact (hc.views k).trans hd
  cases cmd with
  | exchange =>
    rcases hx with ⟨e, rfl⟩ | ⟨_, u, v, m', ju, eu, ju', eq⟩
    · rw [← e, Function.update_eq_self] at he
      exact ⟨whole, by rw [he]; exact hc.cur, hc.memory.trans hd, fun i => (hc.views i).trans hd⟩
    · exact substPart u v _ _ m' eq ju (R.erase_frame ju (eu.symm ▸ hj)) ju' (R.erase_lift p')
        (R.cur_mono (R.cur_lift p') (RA.View.le_sup_right _ _)) ((R.supp_lift p').subset.trans hp')
        ((RA.View.supp_sup_subset _ _).trans
          (Finset.union_subset ((hc.views i).trans hd) ((R.supp_vlift p').trans hp')))
  | act k a b =>
    obtain ⟨V, m', act, eq⟩ := hx
    obtain ⟨u, v, ju, eu, ev⟩ := R.erase_split hj
    obtain ⟨u', ju', cu', nv, nu'⟩ := R.act_cur k a ((eu.symm ▸ hc.cur i).cur (.of_join_left ju))
      ju (eu.symm ▸ ha.2.2.1) B b V m' act
    have eu' : R.erase u' = p' := by
      rw [eq, ← ev] at hj'
      exact join_cancel (R.erase_join ju') hj'
    have n := hc.memory.trans hd
    rw [R.w1 _ _ _ ju] at n
    have nk := Finset.union_subset (ha.1.trans hd) ((hc.views i).trans hd)
    exact substPart u v u' V m' eq ju ev ju' eu' cu'
      (nu'.trans (Finset.union_subset (Finset.union_subset nk (Finset.subset_union_left.trans n)) ha.2.1))
      (nv.trans (Finset.union_subset nk ha.2.1))

end SSA.RAOpenRuns.Proofs
