module

public import Silmaril.Proofs.SSA.RestrictiveExits.Typing
public import Silmaril.Proofs.SSA.RestrictiveExits.Semantic

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}
  {Sg : Specs I} {B : S.Ty} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool}

variable {L : LTyR T.parts Γ l} {M : Refinement T Γ p} {u v : LTm S Γ l p}

theorem transfer (a : ConcurrentSyntax.BasicEq u v) (h : Admits Sg B L (u.emb T) M) :
    Admits Sg B L (v.emb T) M := fun γ => by rw [← wp_equal a]; exact h γ

private theorem axiomStep (a : LAx u v) (h : Admits Sg B L (u.emb T) M)
    (i : Admits Sg B L (v.emb T) M) : CEq Sg 𝓔 (empty T) b (equation L u v M) := by
  cases p with
  | reg => exact a.cder_reg (typed_reg h).choose_spec (typed_reg i).choose_spec
  | lab k => exact .effLab (a.cder_lab (typed_lab h) (typed_lab i)) rfl (LTyR.set_set _ _ _)

private theorem restrictLab {s t : Lbl S Γ l k} {N : LTyR T.parts Γ k}
    (h : Admits Sg B L (s.emb T) N)
    (a : CDer Sg 𝓔 (empty T) (.eqLab b L (s.emb T) (t.emb T) (lab Sg B L s))) :
    CEq Sg 𝓔 (empty T) b (equation L s t N) :=
  .effLab (.eqSubLab a (lab_sub h)) rfl (LTyR.set_set _ _ _)

private theorem slot {A D C : S.Ty} (v : Tm S .pure Γ C) (r : Reg S (D :: A :: Γ) l) :
    (r.ren Ren.wk.lift.lift).subst ((Subst.id Γ).cons v).lift.lift = r := by
  rw [LTm.subst_ren, ← Subst.lift_renL, ← Subst.lift_renL, Subst.renL_wk_cons,
    Subst.lift_id, Subst.lift_id, LTm.subst_id]

private theorem value {A : S.Ty} {x y : Tm S .pure Γ A} {P : CAssn T Γ}
    (hv : VEqv x y) (c : Reg S (A :: Γ) l) {r s : Reg S Γ l}
    (i : Admits Sg B L (s.emb T) P) (er : c.subst₁ x = r) (es : c.subst₁ y = s) :
    CDer Sg 𝓔 (empty T) (.eqReg b L (r.emb T) (s.emb T) P) := by
  subst r
  subst s
  have h : Admits Sg B L ((c.subst₁ x).emb T) P := by
    intro γ
    simpa only [LTm.subst₁, LTm.emb_subst, wp_subst, Model.substEnv_cons, hv.val_eq I γ] using i γ
  exact hv.cder_subst₁ c (typed_reg h).choose_spec (typed_reg i).choose_spec

theorem derive (a : ConcurrentSyntax.BasicEq u v) (h : Admits Sg B L (u.emb T) M) :
    CEq Sg 𝓔 (empty T) b (equation L u v M) := by
  have i := transfer a h
  induction a with
  | @refl _ Γ l p u =>
    cases p with
    | reg => exact .reflReg (typed_reg h).choose_spec
    | lab k => exact .effLab (.reflLab (typed_lab h)) rfl (LTyR.set_set _ _ _)
  | @symm _ Γ l p _ _ _ ih =>
    cases p with
    | reg => exact .symmReg (ih i h)
    | lab _ => exact .symmLab (ih i h)
  | @trans _ Γ l p _ _ _ a _ ih ik =>
    have j := transfer a h
    cases p with
    | reg => exact .transReg (ih h j) (ik j i)
    | lab _ => exact .transLab (ih h j) (ik j i)
  | @fst_congr _ Γ l k m t t' a ih =>
    have j := lab_self Sg B L t
    exact restrictLab h (.congFst (ih j (transfer a j)))
  | @snd_congr _ Γ l k m t t' a ih =>
    have j := lab_self Sg B L t
    exact restrictLab h (.congSnd (ih j (transfer a j)))
  | pair_congr _ a d ih ik =>
    cases M with
    | prod N K =>
      exact .congPair (ih (fun γ x => h γ (.inl x)) (fun γ x => i γ (.inl x)))
        (ik (fun γ x => h γ (.inr x)) (fun γ x => i γ (.inr x)))
  | @fix_congr _ Γ l k m s s' t t' a d ih ik =>
    have j := lab_self Sg B L s
    have g := lab_fix Sg B L s t
    exact restrictLab h (.congFix (ih j (transfer a j)) (ik g (transfer d g)))
  | @slet_congr _ Γ l k p s s' t t' a d ih ik =>
    have j := lab_self Sg B L s
    have g := slet_in h
    cases p with
    | lab _ => exact .congSletLab (ih j (transfer a j)) (ik g (transfer d g))
    | reg => exact .congSletReg (ih j (transfer a j)) (ik g (transfer d g))
  | lam_congr _ _ ih =>
    cases M with | arr A P φ => exact .congLam φ (ih (lam_in h) (lam_in i))
  | @app_congr _ Γ l A t t' v w a hv ih =>
    have j := lab_self Sg B L t
    refine .transReg (.eqConseq (.congApp (ih j (transfer a j)) v) (app_in t v h))
      (value (r := .app t' v) hv (.app t'.wk (.var .z)) i ?_ ?_)
    all_goals simp only [LTm.subst, LTm.subst₁_wk, Tm.subst, Tm.up_pure]; rfl
  | @let_congr _ Γ l A v w r s hv a ih =>
    have j := let_in h
    refine .transReg (.congLet (ih j (transfer a j)))
      (value (r := .let_ v s) hv (.let_ (.var .z) s.wk₁) i ?_ ?_)
    all_goals simp only [LTm.subst, LTm.wk₁_subst_lift_cons, Subst.lift_id,
      LTm.subst_id, Tm.subst, Tm.up_pure]; rfl
  | @op_congr _ Γ l f v w r s hv a ih =>
    have j := reg_self Sg B L.wk r
    refine .transReg (eq_op (ih j (transfer a j)) (op_in h))
      (value (r := .op f v s) hv (.op f (.var .z) s.wk₁) i ?_ ?_)
    all_goals simp only [LTm.subst, LTm.wk₁_subst_lift_cons, Subst.lift_id,
      LTm.subst_id, Tm.subst, Tm.up_pure]; rfl
  | @letpair_congr _ Γ l A D v w r s hv a ih =>
    have j := pair_in h
    refine .transReg (.congLetpair (ih j (transfer a j)))
      (value (r := .letpair v s) hv (.letpair (.var .z) (s.ren Ren.wk.lift.lift)) i ?_ ?_)
    all_goals simp only [LTm.subst, slot, Tm.subst, Tm.up_pure]; rfl
  | @case_congr _ Γ l A D v w r s t u hv a d ih ik =>
    obtain ⟨j, g⟩ := case_in h
    refine .transReg (.congCase (ih j (transfer a j)) (ik g (transfer d g)))
      (value (r := .case v s u) hv (.case (.var .z) s.wk₁ u.wk₁) i ?_ ?_)
    all_goals simp only [LTm.subst, LTm.wk₁_subst_lift_cons, Subst.lift_id,
      LTm.subst_id, Tm.subst, Tm.up_pure]; rfl
  | abort_congr _ hv =>
    refine value hv (.abort (.var .z)) i ?_ ?_
    all_goals simp only [LTm.subst, Tm.subst, Tm.up_pure]; rfl
  | fix_unif no => exact (no rfl).elim
  | _ => refine axiomStep ?_ h i; rule_by_tag SSA.LAx

end Silmaril.SSA.RestrictiveExits.Proofs
