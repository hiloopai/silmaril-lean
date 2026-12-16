module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Sched.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Sched.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type}

namespace Views

variable [DecidableEq 𝔸]

theorem proof_view_setView_of_ne (𝒱 : Views 𝔸) {i j : Thr 𝔸} (h : j ≠ i) (V : RA.View 𝔸) :
    (𝒱.setView i V).view j = 𝒱.view j := by
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      show ((𝒱.thr.insert a V).val b).getD RA.View.zero = _
      rw [FMap.val_insert_of_ne _ (fun e => h (congrArg Sum.inl e))]
      rfl
    | inr u => rfl
  | inr u =>
    cases j with
    | inl b => rfl
    | inr u' => exact (h rfl).elim

theorem proof_view_dropThr_of_ne (𝒱 : Views 𝔸) {a : 𝔸} {j : Thr 𝔸} (h : j ≠ Sum.inl a) :
    (𝒱.dropThr a).view j = 𝒱.view j := by
  cases j with
  | inl b =>
    show ((𝒱.thr.erase a).val b).getD RA.View.zero = _
    rw [FMap.val_erase_of_ne _ (fun e => h (congrArg Sum.inl e))]
    rfl
  | inr u => rfl

variable [Infinite 𝔸]

theorem proof_supp_eq (𝒱 : Views 𝔸) :
    supp (𝔸 := 𝔸) 𝒱 = supp 𝒱.main ∪ (supp 𝒱.thr ∪ supp 𝒱.lk) := by
  show supp (𝔸 := 𝔸) ((𝒱.main, 𝒱.thr, 𝒱.lk) :
    RA.View 𝔸 × FMap 𝔸 (RA.View 𝔸) × FMap 𝔸 (RA.View 𝔸)) = _
  rw [supp_prod, supp_prod]

theorem proof_supp_view_subset (𝒱 : Views 𝔸) (i : Thr 𝔸) : supp (𝔸 := 𝔸) (𝒱.view i) ⊆ supp 𝒱 := by
  rw [proof_supp_eq]
  cases i with
  | inl a =>
    rw [view_inl]
    cases e : 𝒱.thr.val a with
    | none =>
      rw [Option.getD_none, RA.View.supp_zero]
      exact Finset.empty_subset _
    | some V =>
      rw [Option.getD_some]
      exact (FMap.supp_val_subset e).trans
        (Finset.subset_union_left.trans Finset.subset_union_right)
  | inr u => exact Finset.subset_union_left

theorem proof_supp_lock_subset (𝒱 : Views 𝔸) (ℓ : 𝔸) : supp (𝔸 := 𝔸) (𝒱.lock ℓ) ⊆ supp 𝒱 := by
  rw [proof_supp_eq]
  unfold lock
  cases e : 𝒱.lk.val ℓ with
  | none =>
    rw [Option.getD_none, RA.View.supp_zero]
    exact Finset.empty_subset _
  | some V =>
    rw [Option.getD_some]
    exact (FMap.supp_val_subset e).trans
      (Finset.subset_union_right.trans Finset.subset_union_right)

end Views

variable [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] (MR : Machine 𝔸 (S.withView 𝔸) Mem) {X : Type} [Nominal 𝔸 X]

variable {MR}

theorem RPoolStep.proof_disjoint_st {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (h : RPoolStep MR c m B c' m') : Disjoint B (supp c.1) := by
  cases h with
  | base _ _ hd _ => exact hd
  | fork _ ha _ _ => exact Finset.disjoint_singleton_left.2 ha
  | newlock _ hl _ _ => exact Finset.disjoint_singleton_left.2 hl
  | join _ _ => exact Finset.disjoint_empty_left _
  | detach _ _ => exact Finset.disjoint_empty_left _
  | acquire _ _ => exact Finset.disjoint_empty_left _
  | release _ _ => exact Finset.disjoint_empty_left _
  | destroy _ _ => exact Finset.disjoint_empty_left _

theorem RPoolStep.proof_disjoint_views {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (h : RPoolStep MR c m B c' m') : Disjoint B (supp c.2) := by
  cases h with
  | base _ _ _ hd => exact hd
  | fork _ _ ha _ => exact Finset.disjoint_singleton_left.2 ha
  | newlock _ _ hl _ => exact Finset.disjoint_singleton_left.2 hl
  | join _ _ => exact Finset.disjoint_empty_left _
  | detach _ _ => exact Finset.disjoint_empty_left _
  | acquire _ _ => exact Finset.disjoint_empty_left _
  | release _ _ => exact Finset.disjoint_empty_left _
  | destroy _ _ => exact Finset.disjoint_empty_left _

theorem RPoolStep.proof_disjoint_mem {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (h : RPoolStep MR c m B c' m') : Disjoint B (supp m) := by
  cases h with
  | base _ hact _ _ =>
    obtain ⟨_, _, _, _, hd⟩ := hact
    exact hd
  | fork _ _ _ ha => exact Finset.disjoint_singleton_left.2 ha
  | newlock _ _ _ hl => exact Finset.disjoint_singleton_left.2 hl
  | join _ _ => exact Finset.disjoint_empty_left _
  | detach _ _ => exact Finset.disjoint_empty_left _
  | acquire _ _ => exact Finset.disjoint_empty_left _
  | release _ _ => exact Finset.disjoint_empty_left _
  | destroy _ _ => exact Finset.disjoint_empty_left _

section Over

variable {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} (R : Over M Mem)

theorem RPoolStep.proof_erase {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (h : RPoolStep R.MR c m B c' m') : M.PoolStep c.1 (R.erase m) B c'.1 (R.erase m') := by
  cases h with
  | base htr hact hd _ => exact .base htr (R.act_erase _ _ _ _ _ _ _ _ hact).1 hd
  | fork htr ha _ ham => exact .fork htr ha fun h => ham (R.supp_erase _ h)
  | join htr hj => exact .join htr hj
  | detach htr hj => exact .detach htr hj
  | newlock htr hl _ hlm => exact .newlock htr hl fun h => hlm (R.supp_erase _ h)
  | acquire htr hl => exact .acquire htr hl
  | release htr hl => exact .release htr hl
  | destroy htr hl => exact .destroy htr hl

theorem proof_rpoolFault_of_poolFault {σ : St 𝔸 S X} {m : Mem} (h : M.PoolFault σ (R.erase m))
    (𝒱 : Views 𝔸) : RPoolFault R.MR (σ, 𝒱) m := by
  generalize hw : R.erase m = w at h
  cases h with
  | base htr hf => exact .base htr (R.act_fault _ _ _ _ (hw ▸ hf))
  | join htr hj => exact .join htr hj
  | detach htr hj => exact .detach htr hj
  | acquire htr hl => exact .acquire htr hl
  | release htr hl => exact .release htr hl
  | destroy htr hl => exact .destroy htr hl

theorem RPoolFault.proof_cases {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {m : Mem}
    (h : RPoolFault R.MR (σ, 𝒱) m) :
    M.PoolFault σ (R.erase m) ∨
      ∃ (i : Thr 𝔸) (k : S.Kind) (v : S.Arg k)
        (κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X),
        σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ) ∧
          R.MR.step (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m = none ∧
          M.step ⟨k, v⟩ (R.erase m) ≠ none := by
  cases h with
  | @base _ _ i k v κ _ htr hf =>
    by_cases h0 : M.step ⟨k, v⟩ (R.erase m) = none
    · exact Or.inl (.base htr h0)
    · exact Or.inr ⟨i, k, v, κ, htr, hf, h0⟩
  | join htr hj => exact Or.inl (.join htr hj)
  | detach htr hj => exact Or.inl (.detach htr hj)
  | acquire htr hl => exact Or.inl (.acquire htr hl)
  | release htr hl => exact Or.inl (.release htr hl)
  | destroy htr hl => exact Or.inl (.destroy htr hl)

theorem proof_supp_arg_subset {σ : St 𝔸 S X} {i : Thr 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X}
    (htr : σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ)) : supp (𝔸 := 𝔸) v ⊆ supp σ :=
  supp_subset fun π hπ =>
    eq_of_heq (ActSig.Act.mk.inj
      (Tree.supports_node_act (St.supports_tree (supp_supports σ) htr) π hπ)).2

theorem proof_rpoolStep_of_poolStep {σ σ' : St 𝔸 S X} {𝒱 : Views 𝔸} {m : Mem} {h' : W} {B : Finset 𝔸}
    (hs : M.PoolStep σ (R.erase m) B σ' h') (hnf : ¬ RPoolFault R.MR (σ, 𝒱) m)
    (hd𝒱 : Disjoint B (supp 𝒱)) (hdm : Disjoint B (supp m)) :
    ∃ 𝒱' m', RPoolStep R.MR (σ, 𝒱) m B (σ', 𝒱') m' ∧ R.erase m' = h' := by
  generalize hw : R.erase m = w at hs
  cases hs with
  | @base i k v κ _ _ _ b htr hact hd =>
    subst hw
    obtain ⟨V', m', hact', he⟩ := R.act_lift k v (𝒱.view i) m (fun h0 => hnf (.base htr h0)) B b
      h' hact (hd.mono_right (proof_supp_arg_subset htr))
      (hd𝒱.mono_right (𝒱.proof_supp_view_subset i)) hdm
    exact ⟨_, m', .base htr hact' hd hd𝒱, he⟩
  | fork htr ha _ =>
    exact ⟨_, m, .fork htr ha (Finset.disjoint_singleton_left.1 hd𝒱)
      (Finset.disjoint_singleton_left.1 hdm), hw⟩
  | join htr hj => exact ⟨_, m, .join htr hj, hw⟩
  | detach htr hj => exact ⟨_, m, .detach htr hj, hw⟩
  | newlock htr hl _ =>
    exact ⟨_, m, .newlock htr hl (Finset.disjoint_singleton_left.1 hd𝒱)
      (Finset.disjoint_singleton_left.1 hdm), hw⟩
  | acquire htr hl => exact ⟨_, m, .acquire htr hl, hw⟩
  | release htr hl => exact ⟨_, m, .release htr hl, hw⟩
  | destroy htr hl => exact ⟨_, m, .destroy htr hl, hw⟩

end Over

end RAV

end SSA
