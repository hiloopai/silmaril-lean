module

public import Silmaril.SSA.Refinement.DivergentChoice.Defs
import Silmaril.Proofs.SSA.Refinement.DivergentChoice

/-!
# Observer moves before divergence

For the choice of releases in Neel Krishnaswami's concurrent refinement §4.5(ii),
an observer can always replay its moves after both cells have been released.
-/

public section

namespace SSA.Refinement.DivergentChoice.Proofs

open Designated.SC.Std Nom SepAlg Machine
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {a b : A} {D B N : Finset A}
  {w h h' g : Heap A} {E : Env A (Heap A)} {q q' : E.Q} {c d : (model A).T PUnit}

/-- The only possible states of the choosing tree, even as the frame changes. -/
private inductive Stage (w : Heap A) (a b : A) : (model A).T PUnit → Heap A → Prop
  | initial : Stage w a b (eitherCell a b) w
  | before (i : A) (hi : i = a ∨ i = b) : Stage w a b (freeBot i) w
  | after (i : A) (hi : i = a ∨ i = b) : Stage w a b ⊥ (w.erase i)

private theorem Stage.step (ha : a ∈ w.dom) (hb : b ∈ w.dom) (r : Stage w a b c h)
    {v v' : Heap A} (hj : Join h g v) (st : (model A).Mt.Step c v B d v') (hj' : Join h' g v') :
    B = ∅ ∧ Stage w a b d h' := by
  cases r with
  | initial =>
    obtain ⟨rfl, rfl, e⟩ := of_step st
    obtain rfl := join_cancel hj' hj
    rcases e with rfl | rfl
    · exact ⟨rfl, .before _ (.inl rfl)⟩
    · exact ⟨rfl, .before _ (.inr rfl)⟩
  | before i hi =>
    have mem : i ∈ w.dom := hi.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
    obtain ⟨rfl, rfl, rfl⟩ := of_free (mem_dom_left hj mem) st
    obtain rfl := join_cancel hj' (Heap.join_erase hj mem)
    exact ⟨rfl, .after i hi⟩
  | after => exact ((model A).Mt.not_step_bot st).elim

private theorem Stage.not_ret (r : Stage w a b c h) (x : PUnit) : c ≠ Tree.ret x := by
  cases r with
  | initial =>
    rw [eitherCell, Machine.Sched.oplus, ← Tree.node_eq_bind]
    exact Ne.symm (Tree.ret_ne_node _ _ _)
  | before => exact Ne.symm (Tree.ret_ne_node _ _ _)
  | after => exact Tree.bot_ne_ret _

omit [Infinite A] in
private theorem commute (w : Heap A) (a b : A) : (w.erase a).erase b = (w.erase b).erase a := by
  apply Heap.ext_val
  funext x
  simp only [Heap.erase_val]
  split <;> split <;> rfl

private theorem Stage.room (r : Stage w a b c h) :
    ((w.erase a).erase b).dom ⊆ h.dom ∧ supp (𝔸 := A) ((w.erase a).erase b) ⊆ supp h := by
  have sub (v : Heap A) (i : A) : (v.erase i).dom ⊆ v.dom ∧ supp (𝔸 := A) (v.erase i) ⊆ supp v :=
    ⟨by rw [Heap.erase_dom]; exact Finset.erase_subset _ _, Heap.supp_erase_subset _ _⟩
  have full := And.intro ((sub (w.erase a) b).1.trans (sub w a).1)
    ((sub (w.erase a) b).2.trans (sub w a).2)
  cases r with
  | initial => exact full
  | before => exact full
  | after i hi =>
    rcases hi with rfl | rfl
    · exact sub _ _
    · rw [commute]
      exact sub _ _

private theorem Stage.fits (r : Stage w a b c h) {v : Heap A} (hj : Join h g v) :
    Join ((w.erase a).erase b) g (Heap.union ((w.erase a).erase b) g) :=
  ⟨hj.1.mono_left r.room.1, rfl⟩

private theorem replay (ha : a ∈ w.dom) (hb : b ∈ w.dom)
    (r : (model A).Mt.ARuns E D c h q B N d h' q') (s : Stage w a b c h) :
    B = ∅ ∧ Stage w a b d h' ∧
      (model A).Mt.ARuns E D (⊥ : (model A).T PUnit) ((w.erase a).erase b) q ∅ N ⊥ ((w.erase a).erase b) q' := by
  induction r with
  | refl => exact ⟨rfl, s, .refl _ _ _ _⟩
  | step hj st hj' _ _ ih =>
    obtain ⟨rfl, next⟩ := s.step ha hb hj st hj'
    simpa only [Finset.union_empty, Finset.empty_union] using ih next
  | move mv hj hd hd' _ ih =>
    obtain ⟨no, next, r'⟩ := ih s
    exact ⟨no, next, .move mv (s.fits hj) hd (hd'.mono_right s.room.2) r'⟩

private theorem replay_inf (ha : a ∈ w.dom) (hb : b ∈ w.dom)
    (r : (model A).Mt.AInfs E D (eitherCell a b) w q) :
    (model A).Mt.AInfs E D (⊥ : (model A).T PUnit) ((w.erase a).erase b) q := by
  refine AInfs.coind (fun K c h q => c = ⊥ ∧ h = (w.erase a).erase b ∧
    ∃ x v, Stage w a b x v ∧ (model A).Mt.AInfs E K x v q)
    ⟨rfl, rfl, _, _, .initial, r⟩ ?_
  rintro K _ _ q ⟨rfl, rfl, _, _, s, hi⟩
  obtain ⟨_, N, _, _, q₁, N₀, q₂, _, r₁, mv, hj, hd, hd', hi'⟩ := hi.unfold
  obtain ⟨rfl, next, r'⟩ := replay ha hb r₁ s
  exact ⟨∅, N, ⊥, _, q₁, N₀, q₂, _, r', mv, next.fits hj, hd,
    hd'.mono_right next.room.2, rfl, rfl, _, _, next, hi'⟩

private theorem release_one (ha : a ∈ h.dom) (fit : E.Fits h q) :
    (model A).Mt.ARuns E D (freeBot a) h q ∅ ∅ ⊥ (h.erase a) q := by
  obtain ⟨_, hj⟩ := fit
  simpa only [Finset.union_empty] using ARuns.step hj (free_step (mem_dom_left hj ha))
    (Heap.join_erase hj ha) (Finset.disjoint_empty_left D) (.refl _ _ _ _)

private theorem release_both (ha : a ∈ h.dom) (hb : b ∈ h.dom) (hne : a ≠ b) (fit : E.Fits h q) :
    (model A).Mt.ARuns E D (bothCells a b) h q ∅ ∅ ⊥ ((h.erase a).erase b) q := by
  obtain ⟨_, hj⟩ := fit
  have j := Heap.join_erase hj ha
  have hmem : b ∈ (h.erase a).dom := by simpa using And.intro hne.symm hb
  simpa only [Finset.union_empty] using ARuns.step hj (both_step (mem_dom_left hj ha) (mem_dom_left hj hb))
    j (Finset.disjoint_empty_left D) (release_one hmem ⟨_, j⟩)

theorem refines (ha : a ∈ w.dom) (hb : b ∈ w.dom) (hne : a ≠ b) :
    (model A).Mt.RefNom D (eitherCell a b) (bothCells a b) w := by
  constructor
  · rintro E _ K q _ _ _ _ _ _ _ ⟨_, x, _, exit, _⟩
    exact ((replay ha hb exit.runs .initial).2.1.not_ret x rfl).elim
  · intro E _ K q _ _ _ fit q' cover
    obtain ⟨_, _, _, _, r⟩ := aCovers_iff.mp cover
    apply (release_both (D := K) ha hb hne fit).covers_of
    simpa only [Finset.union_empty] using (replay ha hb r .initial).2.2.covers
  · intro E _ K q _ _ _ fit q' div
    obtain ⟨_, _, _, _, r, _⟩ := aDivAt_iff.mp div
    apply (release_both (D := K) ha hb hne fit).divAt_of
    simpa only [Finset.union_empty] using (replay ha hb r .initial).2.2.divAt (ADiv.bot _ _ _)
  · intro E _ K q _ _ _ fit hi
    apply (release_both (D := K) ha hb hne fit).infs
    simpa only [Finset.union_empty] using replay_inf ha hb hi

/-! ## Exact availability of frames -/

omit [Infinite A] in
private theorem demand_start (w g : Heap A) : (demand g).Fits w false :=
  ⟨w, join_emp w⟩

private theorem claim (r : (model A).Mt.ARuns (demand g) D c w false B ∅ d h false)
    (hd : Disjoint h.dom g.dom) : (model A).Mt.ACovers (demand g) D c w false true := by
  apply r.covers_of
  apply ARuns.covers
    (ARuns.move (E := demand g) (q := false) (q' := true) (acc := true) (N := ∅)
      ⟨rfl, rfl, rfl, rfl⟩ (Heap.join_iff.mpr ⟨hd, rfl⟩) (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) (.refl _ _ _ _))

theorem covers_either (ha : a ∈ w.dom) (hb : b ∈ w.dom) :
    (model A).Mt.ACovers (demand g) D (eitherCell a b) w false true ↔
      Disjoint (w.dom.erase a) g.dom ∨ Disjoint (w.dom.erase b) g.dom := by
  constructor
  · intro cover
    obtain ⟨_, _, _, _, r⟩ := aCovers_iff.mp cover
    obtain ⟨_, hj⟩ := r.fits (demand_start w g)
    have hd := (Heap.join_iff.mp hj).1
    cases (replay ha hb r .initial).2.1 with
    | initial => exact .inl (hd.mono_left (Finset.erase_subset _ _))
    | before => exact .inl (hd.mono_left (Finset.erase_subset _ _))
    | after i hi =>
      rw [Heap.erase_dom] at hd
      rcases hi with rfl | rfl
      · exact .inl hd
      · exact .inr hd
  · have branch (i : A) (mem : i ∈ w.dom)
        (st : (model A).Mt.Step (eitherCell a b) w ∅ (freeBot i) w)
        (hd : Disjoint (w.dom.erase i) g.dom) :
        (model A).Mt.ACovers (demand g) D (eitherCell a b) w false true := by
      have hf : Join w ((demand g).frame false) w := join_emp w
      have r := ARuns.step hf st hf (Finset.disjoint_empty_left D)
        (release_one mem (demand_start w g))
      rw [Finset.union_empty] at r
      exact claim r (by simpa using hd)
    exact fun h => h.elim (branch a ha (choose_step ha hb).1) (branch b hb (choose_step ha hb).2)

theorem covers_both (ha : a ∈ w.dom) (hb : b ∈ w.dom) (hne : a ≠ b)
    (hd : Disjoint ((w.dom.erase a).erase b) g.dom) :
    (model A).Mt.ACovers (demand g) D (bothCells a b) w false true :=
  claim (release_both ha hb hne (demand_start w g)) (by simpa using hd)

private instance (g : Heap A) : MulAction (FinPerm A) (demand g).Q where
  smul _ q := q
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem named (hg : supp g ⊆ D) : (demand g).Named D := by
  constructor
  · intro π hp q
    cases q
    · exact (NomSepAlg.smul_emp π).symm
    · exact (smul_eq_of_fixes_supp (fun i hi => hp i (hg hi))).symm
  · rintro π _ q _ _ q' ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, Finset.map_empty _, rfl, rfl⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ => rfl

theorem not_reverse (ha : a ∈ w.dom) (hb : b ∈ w.dom) (hne : a ≠ b) :
    ¬ (model A).Mt.RefNom D (bothCells a b) (eitherCell a b) w := by
  intro rev
  let g := (Heap.single a (.name a)).set b (.name b)
  let K := D ∪ supp g
  have hg : g.dom = {b, a} := by simp [g]
  have yes := covers_both (D := K) (g := g) ha hb hne
    (by simp [hg, Finset.disjoint_insert_right, Finset.disjoint_singleton_right])
  have cover := rev.covers (demand g) K false Finset.subset_union_left
    (named Finset.subset_union_right) (fun _ _ => rfl) (demand_start w g) true yes
  rcases (covers_either ha hb).mp cover with hd | hd
  · exact Finset.disjoint_left.mp hd (Finset.mem_erase.mpr ⟨hne.symm, hb⟩) (by simp [hg])
  · exact Finset.disjoint_left.mp hd (Finset.mem_erase.mpr ⟨hne, ha⟩) (by simp [hg])

/-! ## What the observer distinguishes about *any* base representative -/

private theorem before_claim {x y : (demand g).Q}
    (r : (model A).Mt.ARuns (demand g) D c w x B N d h y) (hx : x = false) (hy : y = true) :
    ∃ v, Visits D c w v ∧ Disjoint v.dom g.dom := by
  induction r with
  | refl => cases hx.symm.trans hy
  | step hj st hj' hd _ ih =>
    obtain ⟨v, ⟨_, _, run⟩, fit⟩ := ih hx hy
    rw [hx] at hj hj'
    exact ⟨v, ⟨_, _, ARuns.step (E := Env.triv A (Heap A)) hj st hj' hd run⟩, fit⟩
  | move mv hj _ _ _ _ =>
    obtain ⟨_, _, _, rfl⟩ := mv
    exact ⟨_, ⟨_, _, ARuns.refl _ _ _ _⟩, hj.1⟩

private theorem before_move {x y : (Env.triv A (Heap A)).Q}
    (r : (model A).Mt.ARuns (Env.triv A (Heap A)) D c w x B N d h y) :
    (model A).Mt.ARuns (demand g) D c w false B N d h false := by
  induction r with
  | refl => exact .refl _ _ _ _
  | step hj st hj' hd _ ih => exact .step hj st hj' hd ih
  | move mv => exact mv.elim

theorem demand_iff :
    (model A).Mt.ACovers (demand g) D c w false true ↔ ∃ v, Visits D c w v ∧ Disjoint v.dom g.dom := by
  constructor
  · intro cover
    obtain ⟨_, _, _, _, r⟩ := aCovers_iff.mp cover
    exact before_claim r rfl rfl
  · rintro ⟨_, ⟨_, _, r⟩, hd⟩
    exact claim (before_move r) hd

theorem vacancies (ha : a ∈ w.dom) (hb : b ∈ w.dom) (hne : a ≠ b) (da : a ∈ D) (db : b ∈ D)
    (eq : (model A).Mt.AgreeNom D (eitherCell a b) c w) :
    (∃ v, Visits D c w v ∧ a ∉ v.dom) ∧ (∃ v, Visits D c w v ∧ b ∉ v.dom) ∧
      ∀ v, Visits D c w v → a ∈ v.dom ∨ b ∈ v.dom := by
  have test (g : Heap A) (hg : supp g ⊆ D) :
      (∃ v, Visits D c w v ∧ Disjoint v.dom g.dom) ↔
        Disjoint (w.dom.erase a) g.dom ∨ Disjoint (w.dom.erase b) g.dom := by
    rw [← demand_iff, ← eq.covers (demand g) D false subset_rfl (named hg)
      (fun _ _ => rfl) (demand_start w g) true, covers_either ha hb]
  have single (i : A) (di : i ∈ D) : supp (Heap.single i (.name i)) ⊆ D := by
    simpa [Heap.supp_single, Val.supp_name] using di
  constructor
  · simpa [Finset.disjoint_singleton_right] using test _ (single a da)
  constructor
  · simpa [Finset.disjoint_singleton_right] using test _ (single b db)
  · intro v r
    by_contra! h
    let g := (Heap.single a (.name a)).set b (.name b)
    have hg : supp g ⊆ D := (Heap.supp_set_subset _ _ _).trans (by
      simpa [Heap.supp_single, Val.supp_name, Finset.insert_subset_iff] using And.intro da db)
    have bad := (test g hg).mp ⟨v, r, by simp [g, Finset.disjoint_insert_right,
      Finset.disjoint_singleton_right, h.1, h.2]⟩
    simp [g, Finset.disjoint_insert_right, Finset.disjoint_singleton_right, ha, hb, hne, hne.symm] at bad

end SSA.Refinement.DivergentChoice.Proofs
