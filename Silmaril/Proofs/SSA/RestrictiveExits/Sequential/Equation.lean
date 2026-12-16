module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Pure
public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Semantic

/-! Lift unrefined calculations using principal labels for loop, substitution and simulation. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

open _root_.SSA.BaseStructure
open _root_.SSA.Conservativity.Sequential (Grades)
variable {Sg : Specs I} {B : S.Ty} {E : EffAlg I} {L : LTyR I Γ l}
  {P : Assn I Γ} {M : LTyR I Γ k}

open _root_.SSA.Conservativity.Sequential (embed_ren embed_subst embed_ssubst)
open ConcurrentSyntax (LabOn LabRule)
variable {u v : LTm S Γ l p} {N : Entry I Γ p} {R : LabRule → Prop}

-- Use the single-step proof from Conservativity with the rule set omitting replace.
theorem ax_reg {L : LTyR I Γ l} {P : Assn I Γ} {r s : Reg S Γ l} {ε ε' : E.E Γ}
    (a : LAx r s) (hr : Stable Sg E (.reg .part L (embed I r) P ε))
    (hs : Stable Sg E (.reg .part L (embed I s) P ε')) :
    Stable Sg E (.eqReg L (embed I r) (embed I s) P) := by
  cases a <;> simp only [embed, embed_subst, embed_ssubst] at hr hs ⊢
  case arr_beta => exact .arrBeta (by decide) hr hs
  case letpair_beta => exact .prodBeta (by decide) hr hs
  case letpair_eta => exact .prodEta (by decide) hr hs
  case case_beta_l => exact .sumBetaL (by decide) hr hs
  case case_beta_r => exact .sumBetaR (by decide) hr hs
  case case_eta => exact .sumEta (by decide) hr hs
  case zero_eta v r => exact .zeroEta (by decide) v hr hs
  case let_beta => exact .letBeta (by decide) hr hs
  case slet_beta => exact .stoupBetaReg (by decide) hr hs

theorem ax_lab {L : LTyR I Γ l} {M : LTyR I Γ k} {t u : Lbl S Γ l k}
    (a : LAx t u) (ht : Stable Sg E (.lab .part L (embed I t) M))
    (hu : Stable Sg E (.lab .part L (embed I u) M)) :
    Stable Sg E (.eqLab L (embed I t) (embed I u) M) := by
  cases a <;> simp only [embed, embed_ren, embed_ssubst] at ht hu ⊢
  case arr_eta => exact .arrEta (by decide) ht hu
  case fst_pair => exact .andBeta1 (by decide) ht hu
  case snd_pair => exact .andBeta2 (by decide) ht hu
  case pair_eta => exact .andEta (by decide) ht hu
  case top_eta => exact .topEta (by decide) ht hu
  case slet_beta => exact .stoupBetaLab (by decide) ht hu
  case fix_beta => exact .fixBeta (by decide) ht hu
  case fix_nat => exact .fixNat (by decide) ht hu
  case fix_diag => exact .fixDiag (by decide) ht hu

theorem as_full (h : LabOn R u v) : LEqv u v := by
  induction h <;> rule_by_tag SSA.LEqv <;> assumption

theorem as_on (h : LEqv u v) : LabOn (fun _ => True) u v := by
  induction h <;> rule_by_tag SSA.ConcurrentSyntax.LabOn <;> first | assumption | trivial

theorem transfer (a : LabOn R u v) (h : Admits Sg B L (embed I u) N) :
    Admits Sg B L (embed I v) N := fun γ => by rw [← wp_equal (as_full a)]; exact h γ

private theorem restrictLab {s t : Lbl S Γ l k}
    (h : Admits Sg B L (embed I s) M)
    (e : Stable Sg E (.eqLab L (embed I s) (embed I t) (lab Sg B L s))) :
    Stable Sg E (equation E L s t M) :=
  .effEqLab (by decide) (.subEq (by decide) e (lab_sub h)) rfl (LTyR.set_set _ _ _)

variable (g : EffectSubst E) (o : OrderLaws E) (a : Grades E)
include g o a

private theorem axiomStep (e : LAx u v) (h : Admits Sg B L (embed I u) N)
    (i : Admits Sg B L (embed I v) N) : Stable Sg E (equation E L u v N) := by
  cases p with
  | reg => exact ax_reg e (typed_reg g o a h) (typed_reg g o a i)
  | lab k =>
    exact .effEqLab (by decide) (ax_lab e (typed_lab g o a h) (typed_lab g o a i))
      rfl (LTyR.set_set _ _ _)

private theorem roundType {s : Lbl S Γ l k} (h : Admits Sg B L (embed I s) M) :
    Stable Sg E (.lab .part (L.set .one) (embed I s) (M.set .none)) :=
  typed_lab g o a (fun γ => by rw [set_at]; exact h γ)

theorem derive {M : Entry I Γ p} (e : LabOn R u v) (ok : R .op_congr → B = .unit)
    (h : Admits Sg B L (embed I u) M) : Stable Sg E (equation E L u v M) := by
  have i := transfer e h
  induction e with
  | @refl _ Γ l p u =>
    cases p with
    | reg => exact .reflReg (by decide) (typed_reg g o a h)
    | lab k => exact .effEqLab (by decide) (.reflLab (by decide) (typed_lab g o a h)) rfl (LTyR.set_set _ _ _)
  | @symm _ Γ l p _ _ _ ih =>
    cases p with
    | reg => exact .symmReg (by decide) (ih i h)
    | lab _ => exact .symmLab (by decide) (ih i h)
  | @trans _ Γ l p _ _ _ a _ ih ik =>
    have j := transfer a h
    cases p with
    | reg => exact .transReg (by decide) (ih h j) (ik j i)
    | lab _ => exact .transLab (by decide) (ih h j) (ik j i)
  | @fst_congr _ Γ l k m t t' a ih =>
    have j := lab_self Sg B L t
    exact restrictLab h (.congFst (by decide) (ih j (transfer a j)))
  | @snd_congr _ Γ l k m t t' a ih =>
    have j := lab_self Sg B L t
    exact restrictLab h (.congSnd (by decide) (ih j (transfer a j)))
  | pair_congr _ a d ih ik =>
    cases M with
    | prod N K =>
      exact .congPair (by decide) (ih (fun γ x => h γ (.inl x)) (fun γ x => i γ (.inl x)))
        (ik (fun γ x => h γ (.inr x)) (fun γ x => i γ (.inr x)))
  | @fix_congr _ Γ l k m s s' t t' a d ih ik =>
    have j := lab_self Sg B L s
    have g := lab_fix Sg B L s t
    exact restrictLab h (.congFix (by decide) (ih j (transfer a j)) (ik g (transfer d g)))
  | @slet_congr _ Γ l k p s s' t t' a d ih ik =>
    have j := lab_self Sg B L s
    have g := slet_in h
    cases p with
    | lab _ => exact .congSletLab (by decide) (ih j (transfer a j)) (ik g (transfer d g))
    | reg => exact .congSletReg (by decide) (ih j (transfer a j)) (ik g (transfer d g))
  | lam_congr _ _ ih =>
    cases M with | arr A P φ => exact .congLam (by decide) (ih (lam_in h) (lam_in i))
  | @app_congr _ Γ l A t t' v w eq hv ih =>
    have j := lab_self Sg B L t
    exact .conseqEq (by decide) (.congApp (by decide) (ih j (transfer eq j)) (hv.val_eq I)) (app_in t v h)
  | let_congr _ hv eq ih =>
    have j := let_in h
    exact .congLet (by decide) (hv.val_eq I) (ih j (transfer eq j))
  | letpair_congr _ hv eq ih =>
    have j := pair_in h
    exact .congLetpair (by decide) (hv.val_eq I) (ih j (transfer eq j))
  | case_congr _ hv eq d ih ik =>
    obtain ⟨j, m⟩ := case_in h
    exact .congCase (by decide) (hv.val_eq I) (ih j (transfer eq j)) (ik m (transfer d m))
  | @op_congr allow Γ l f v w r s hv eq ih =>
    obtain rfl := ok allow
    have j := reg_self Sg .unit L.wk r
    exact eq_op g (hv.val_eq I) (ih j (transfer eq j)) (op_in h)
  | @abort_congr _ _ _ v w _ =>
    exact .zeroEta (by decide) v (typed_reg g o a h) (typed_reg g o a i)
  | @fix_unif _ Γ l k m n s x t t' hp eq ih =>
    let K := lab Sg B L s
    let U := lab Sg B L (.fix s t)
    let V := lab Sg B L (.fix s t')
    have j := lab_self Sg B L (.fix s t)
    have z : Admits Sg B L (embed I (x.ssubst (.fix s t'))) U := fun γ => by
      rw [← wp_equal (.fix_unif s x t t' hp (as_full eq))]
      exact j γ
    have hx : Admits Sg B V (embed I x) U := fun γ => by
      rw [lab_at]
      simpa only [embed_ssubst, wp_ssubst] using z γ
    have right : Admits Sg B (.prod K V) (embed I (x.ssubst t')) U := fun γ => by
      rw [embed_ssubst, wp_ssubst]
      exact (hx γ).trans (mono (embed I x) γ (lab_fix Sg B L s t' γ))
    have left := transfer (as_on (.symm (as_full eq))) right
    have step := ih left right
    have ht := typed_lab g o a j
    have hz := typed_lab g o a z
    rw [lab_set] at ht
    rw [show U.set .none = U from lab_set _ _ _ _] at hz
    simp only [equation, embed_ssubst, embed] at ht hz step
    apply restrictLab h
    simp only [embed_ssubst, embed]
    exact .fixSim (by decide) (φh := Fx.one) (Or.inl trivial)
      (roundType g o a (lab_fix Sg B L s t)) (roundType g o a (lab_fix Sg B L s t'))
      (pure_label o a hp hx) ht hz step
  | _ => refine axiomStep g o a ?_ h i; rule_by_tag SSA.LAx

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
