module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Inputs

/-! Reconstruct partial typings at a context-stable bound. -/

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

private def Built (Sg : Specs I) (B : S.Ty) (E : EffAlg I) (L : LTyR I Γ l) :
    {p : S.CTy} → LTm S Γ l p → Prop
  | .reg, r => ∀ P, Admits Sg B L (embed I r) P → Stable Sg E (.reg .part L (embed I r) P E.inhale)
  | .lab _, t => Stable Sg E (.lab .part L (embed I t) (lab Sg B L t))

variable (g : EffectSubst E) (o : OrderLaws E) (a : Grades E)
include g o a in
private theorem built (u : LTm S Γ l p) (L : LTyR I Γ l) : Built Sg B E L u := by
  induction u with
  | stoup =>
    apply On.subLab (by decide) (.stoup (by decide))
    rw [← lab_set]
    exact sub _ _ (lab_self Sg B L .stoup)
  | top => exact .top (by decide)
  | fst t ih => exact .fst (by decide) (ih L)
  | snd t ih => exact .snd (by decide) (ih L)
  | pair s t ih ik => exact .pair (by decide) (ih L) (ik L)
  | fix s t ih ik =>
    have ht := On.subLab (by decide) (ik _) (lab_sub (lab_fix Sg B L s t))
    rw [lab_set] at ht
    exact .fix (by decide) (ih L) ht
  | lam r ih =>
    have hr := ih L.wk _ (lam_in (lab_self Sg B L (.lam r)))
    exact .subLab (by decide) (.lam (by decide) hr) (.arr (fun _ _ hx => hx) (Fx.le_none _))
  | app t v ih =>
    intro P h
    exact .conseq (by decide) (.app (by decide) (ih L) v
      ⟨E.not_inhale .ro, E.not_inhale .det, E.not_inhale .nb⟩) (app_in t v h)
  | abort v => exact fun _ _ => .subEffectReg (by decide) (.abort (by decide) v) (o.one_le _ _)
  | let_ v r ih =>
    intro P h
    exact .let_ (by decide) (by rw [a.wkBound]; exact ih _ _ (let_in h))
  | letpair v r ih =>
    intro P h
    exact .letpair (by decide) (by rw [a.wkBound, a.wkBound]; exact ih _ _ (pair_in h))
  | case v r s ih ik =>
    intro P h
    refine .subEffectReg (by decide) (.case (by decide) ?_ ?_)
      (o.le_conseq a.joinBound (fun _ _ _ => trivial))
    · rw [a.wkBound]; exact ih _ _ (case_in h).1
    · rw [a.wkBound]; exact ik _ _ (case_in h).2
  | op f v r ih =>
    intro P h
    exact .subEffectReg (by decide) (type_op g (by rw [a.wkBound]; exact ih _ _ (reg_self Sg B L.wk r))
      (op_in h)) (o.le_conseq (a.opBound f v) (fun _ _ _ => trivial))
  | @slet Γ l k p s u ih ik =>
    cases p with
    | lab m =>
      have ht := On.subLab (by decide) (ik _) (lab_sub (slet_in (lab_self Sg B L (.slet s u))))
      rw [lab_set] at ht
      exact .sletLab (by decide) (ih L) ht
    | reg =>
      intro P h
      exact .sletReg (by decide) (ih L) (ik _ _ (slet_in h))

include g o a in
theorem typed_reg {r : Reg S Γ l} (h : Admits Sg B L (embed I r) P) :
    Stable Sg E (.reg .part L (embed I r) P E.inhale) :=
  built g o a r L P h

include g o a in
theorem typed_lab {t : Lbl S Γ l k} (h : Admits Sg B L (embed I t) M) :
    Stable Sg E (.lab .part L (embed I t) (M.set .none)) :=
  .subLab (by decide) (built g o a t L) (lab_sub h)

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
