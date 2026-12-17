module

public import Silmaril.Proofs.SSA.RestrictiveExits.Divergence.Regions

/-! Project each entry to a real region and recover the whole label by η. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Divergence.Arguments
open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N
local notation "T" => thr N
local notation "D" => CDer (specs N) (eff N) (ax N)

variable {s t : Lbl sig Γ l k} {L : LTyR (thr N).parts Γ l}
  {K : LTyR (thr N).parts Γ k} {g : Owned (thr N)} {γ : (model N).env Γ}
local notation "M" => Model.Mt (model N)

private theorem call {A : sig.Ty} (s : Lbl sig Γ l (.arr A)) (γ : (I).env Γ) (x : (I).ty A) :
    ((LTm.app s.wk (.var .z)).emb T).den (γ, x) = (s.emb T).den γ x := by
  simp only [LTm.emb, LTm.wk, LTm.emb_ren, CTm.den, Model.val]
  exact congrFun ((s.emb T).den_wk γ x) x

theorem label_at (s : Lbl sig Γ l k) (K : LTyR (thr N).parts Γ k) (γ : (I).env Γ) (x : (I).lab k) :
    (label s K).at γ x = {g | g ∈ K.at γ x ∧ (M).Diverges (Tree.cut ((s.emb T).den γ x)) g.1.1} := by
  induction K with
  | top => exact x.elim
  | prod K H i j => cases x <;> first | exact i (.fst s) _ | exact j (.snd s) _
  | arr =>
    simp only [label, region, LTyR.at, MayDiverge]
    erw [call s γ x]

theorem sub_label (s : Lbl sig Γ l k) (K : LTyR (thr N).parts Γ k) : SubD K (label s K) := by
  induction K with
  | top => exact .top
  | prod _ _ i j => exact .prod (i (.fst s)) (j (.snd s))
  | arr => exact .arr (fun _ _ h => h.1) (Fx.le_refl _)

private theorem jump {A : sig.Ty} {s : Lbl sig Γ l (.arr A)} {P : CAssn (thr N) (A :: Γ)} {φ : Fx}
    (d : D (.lab .part L (s.emb T) (.arr A P φ))) :
    D (.reg .part L.wk ((LTm.app s.wk (.var .z)).emb T) P φ) := by
  simp only [LTm.emb, LTm.wk, LTm.emb_ren]
  apply CDer.conseq .part (.app .part (d.wk' ax_substClosed A) (.var .z) (Fx.le_refl _))
  rintro ⟨γ, x⟩ w k
  simp only [Assn.subst, Assn.map, Model.val]
  exact k

theorem total_lab_iff :
    D (.lab .tot L (s.emb T) K) ↔ D (.lab .part L (s.emb T) K) ∧
      ∀ γ x g, g ∈ K.at γ x → ¬ (M).Diverges (Tree.cut ((s.emb T).den γ x)) g.1.1 := by
  constructor
  · intro d
    have v := CDer.valid_std equivariant noInvent Heap.w1 w2 localAct specs_valid
      (teqEq N) sat_teqEq_inner keepsEff_teqEq d
    refine ⟨.forgetLab d, ?_⟩
    intro γ x g i
    obtain ⟨m, O, h⟩ := exists_allows g.2
    have u := v.1 γ x g i _ Finset.subset_union_left Finset.subset_union_right m O h
    exact Machine.SafeDTot.not_diverges_cut (Model.mt_equivariant equivariant)
      (Model.mt_noInvent noInvent Heap.w1) trivial u emp g.1.1 (join_emp _)
  · rintro ⟨d, nd⟩
    induction K with
    | top => exact Terminating.same_lab (LEqv.top_eta s).symm (.top .tot)
    | prod K H ih ik =>
      apply Terminating.same_lab (LEqv.pair_eta s)
      exact .pair .tot (ih (.fst .part d) (fun γ x => nd γ (.inl x)))
        (ik (.snd .part d) (fun γ x => nd γ (.inr x)))
    | arr =>
      apply Terminating.same_lab (LEqv.arr_eta s)
      refine .lam .tot (total_reg_iff.mpr ⟨jump d, ?_⟩)
      rintro ⟨γ, x⟩ g i
      rw [MayDiverge, call]
      exact nd γ x g i

theorem equation_lab_iff {b : Bool} (e : LEqv s t)
    (d : D (.lab .part L (s.emb T) K)) (f : D (.lab .part L (t.emb T) K)) :
    D (.eqLab b L (s.emb T) (t.emb T) K) ↔ D (.eqLab b L (s.emb T) (t.emb T) (label s K)) := by
  refine ⟨fun h => .eqSubLab h (sub_label s K), fun h => ?_⟩
  induction K with
  | top => exact h
  | prod K H ih ik =>
    have a := CDer.andEta (b := b) (.pair .part (.fst .part d) (.snd .part d)) d
    have z := CDer.andEta (b := b) (.pair .part (.fst .part f) (.snd .part f)) f
    have i := ih (.fst_congr e) (.fst .part d) (.fst .part f) (.congFst h)
    have j := ik (.snd_congr e) (.snd .part d) (.snd .part f) (.congSnd h)
    exact .transLab (.symmLab a) (.transLab (.congPair i j) z)
  | arr A P φ =>
    have u := jump d
    have v := jump f
    have a : D (.eqReg b L.wk ((LTm.app s.wk (.var .z)).emb T) ((LTm.app t.wk (.var .z)).emb T) P) := by
      apply (equation_reg_iff (.app_congr e.wk (.refl _)) u).mpr
      simp only [LTm.emb, LTm.wk, LTm.emb_ren]
      apply CDer.eqConseq (.congApp (h.wk' ax_substClosed A) (.var .z))
      rintro ⟨γ, x⟩ w i
      simp only [Assn.subst, Assn.map, Model.val]
      exact i
    simp only [LTm.emb, LTm.wk, LTm.emb_ren] at a u v
    exact .transLab (.symmLab (.arrEta (.lam .part u) d))
      (.transLab (.congLam φ a) (.arrEta (.lam .part v) f))

theorem agree_lab (e : LEqv s t) (d : D (.lab .part L (s.emb T) K)) (x : (I).lab k) (i : g ∈ K.at γ x) :
    (M).Diverges (Tree.cut ((s.emb T).den γ x)) g.1.1 ↔
      (M).Diverges (Tree.cut ((t.emb T).den γ x)) g.1.1 := by
  induction K with
  | top => exact x.elim
  | prod _ _ ih ik =>
    cases x with
    | inl y => exact ih (.fst_congr e) (.fst .part d) y i
    | inr y => exact ik (.snd_congr e) (.snd .part d) y i
  | arr =>
    have k := agree (.app_congr e.wk (.refl _)) (jump d) (γ := (γ, x)) i
    erw [MayDiverge, MayDiverge, call s γ x, call t γ x] at k
    exact k

end Silmaril.SSA.RestrictiveExits.Divergence.Arguments
