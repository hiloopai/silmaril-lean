module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Typing

/-! A pure simulation is total and deterministic at its computed input. -/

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

theorem set_at (L : LTyR I Γ l) (φ : Fx) (γ) : (L.set φ).at γ = L.at γ :=
  funext (LTyR.at_set L φ γ)

private theorem wk_set (L : LTyR I Γ l) (A : S.Ty) :
    (L.set .one).wk (A := A) = L.wk.set .one := by
  induction L with
  | top | arr => rfl
  | prod _ _ ih ik => exact congrArg₂ LTyR.prod ih ik

private theorem sub_one (L N : LTyR I Γ l) (h : ∀ γ, N.at γ ≤ L.at γ) :
    SubD (L.set .one) (N.set .one) := by
  induction L with
  | top => cases N; exact .top
  | arr => cases N; exact .arr (fun y => h y.1 y.2) (Fx.le_refl _)
  | prod K M ih ik =>
    cases N
    exact .prod (ih _ (fun γ x => h γ (.inl x))) (ik _ (fun γ x => h γ (.inr x)))

private def PureBuilt (Sg : Specs I) (B : S.Ty) (E : EffAlg I) (L : LTyR I Γ l) :
    {p : S.CTy} → LTm S Γ l p → Prop
  | .reg, r => ∀ P, Admits Sg B L (embed I r) P → Stable Sg E (.reg .tot (L.set .one) (embed I r) P E.one)
  | .lab _, t => Stable Sg E (.lab .tot (L.set .one) (embed I t) ((lab Sg B L t).set .one))

private theorem pure_built (o : OrderLaws E) (a : Grades E) {u : LTm S Γ l p}
    (hu : u.Pure) (L : LTyR I Γ l) : PureBuilt Sg B E L u := by
  induction hu with
  | stoup => exact .subLab (by decide) (.stoup (by decide)) (sub_one _ _ (lab_self Sg B L .stoup))
  | top => exact .top (by decide)
  | fst _ ih => exact .fst (by decide) (ih L)
  | snd _ ih => exact .snd (by decide) (ih L)
  | pair _ _ ih ik => exact .pair (by decide) (ih L) (ik L)
  | @lam _ _ _ r _ ih =>
    have hr := ih L.wk _ (lam_in (lab_self Sg B L (.lam r)))
    rw [← wk_set] at hr
    have ht := On.lam (by decide) hr
    rw [a.pure] at ht
    exact ht
  | @app _ _ _ t v _ ih =>
    intro P h
    exact .conseq (by decide) (.app (by decide) (ih L) v (by rw [a.pure]; exact Fx.le_refl _)) (app_in t v h)
  | abort v => exact fun _ _ => .abort (by decide) v
  | let_ v _ ih =>
    intro P h
    exact .let_ (by decide) (by rw [a.wkOne, wk_set]; exact ih _ _ (let_in h))
  | letpair v _ ih =>
    intro P h
    exact .letpair (by decide) (by rw [a.wkOne, a.wkOne, wk_set, wk_set]; exact ih _ _ (pair_in h))
  | case v _ _ ih ik =>
    intro P h
    refine .subEffectReg (by decide) (.case (by decide) ?_ ?_)
      (o.le_conseq a.joinOne (fun _ _ _ => trivial))
    · rw [a.wkOne, wk_set]; exact ih _ _ (case_in h).1
    · rw [a.wkOne, wk_set]; exact ik _ _ (case_in h).2
  | @slet Γ l k p s u _ _ ih ik =>
    cases p with
    | lab m =>
      apply On.sletLab (by decide) (ih L)
      refine .subLab (by decide) (ik _) (sub_one _ _ ?_)
      intro γ
      rw [lab_at, lab_at, lab_at]
      exact le_rfl
    | reg =>
      intro P h
      exact .sletReg (by decide) (ih L) (ik _ _ (slet_in h))

theorem pure_label (o : OrderLaws E) (a : Grades E) {t : Lbl S Γ l k}
    (hp : t.Pure) (h : Admits Sg B L (embed I t) M) :
    Stable Sg E (.lab .tot (L.set .one) (embed I t) (M.set .one)) :=
  .subLab (by decide) (pure_built o a hp L) (sub_one _ _ (fun γ => by rw [lab_at]; exact h γ))

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
