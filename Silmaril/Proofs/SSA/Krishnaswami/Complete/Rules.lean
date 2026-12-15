module

public import Silmaril.SSA.Krishnaswami.Complete.Rules.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/Rules.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open Tm

namespace Eqv

variable {Γ : Ctx S}

theorem proof_case_case {A B C D E : S.Ty} (a : Tm S .imp Γ (.sum A B))
    (b : Tm S .imp (A :: Γ) (.sum C D)) (c : Tm S .imp (B :: Γ) (.sum C D))
    (d : Tm S .imp (C :: Γ) E) (e : Tm S .imp (D :: Γ) E) :
    Eqv (case (case a b c) d e) (case a (case b d.wk₁ e.wk₁) (case c d.wk₁ e.wk₁)) := by
  have h1 := Eqv.case_bind (case a b c) d e
  have h2 := Eqv.let_case a b c (case (var .z) d.wk₁ e.wk₁)
  have h3 := Eqv.case_bind b (d.wk₁ (C := A)) e.wk₁
  have h4 := Eqv.case_bind c (d.wk₁ (C := B)) e.wk₁
  have e₁ : ∀ X : S.Ty, (case (var .z) d.wk₁ e.wk₁ : Tm S .imp (.sum C D :: Γ) E).wk₁ (C := X)
      = case (var .z) d.wk₁₂ e.wk₁₂ := by
    intro X
    simp only [Tm.wk₁, Tm.ren, Ren.lift]
    rw [wk₁_ren_wk_lift_lift, wk₁_ren_wk_lift_lift]
  rw [e₁, e₁] at h2
  rw [wk₁_wk₁, wk₁_wk₁] at h3 h4
  exact h1.trans (h2.trans (.case_congr (.refl a) h3.symm h4.symm))

theorem proof_letpair_pure {A B C : S.Ty} (v : Tm S .pure Γ (.prod A B))
    (c : Tm S .imp (B :: A :: Γ) C) : Eqv (letpair v.up c) (c.subst₂ (pr₁ v) (pr₂ v)) := by
  have h := Eqv.letpair_eta_pure v
    (c.subst ((Subst.wk.cons (pr₁ (.var .z))).cons (pr₂ (.var .z))))
  have e₁ : Tm.subst₁ (c.subst ((Subst.wk.cons (pr₁ (.var .z))).cons (pr₂ (.var .z)))) v
      = c.subst₂ (pr₁ v) (pr₂ v) := by
    simp only [Tm.subst₁, Tm.subst₂, subst_subst]
    congr 1
    funext D x
    match x with
    | .z => simp only [tmnorm]
    | .s .z => simp only [tmnorm]
    | .s (.s x) => simp only [tmnorm]
  have e₂ : Eqv (Tm.subst Subst.pair
      (c.subst ((Subst.wk.cons (pr₁ (.var .z))).cons (pr₂ (.var .z))))) c := by
    rw [subst_subst]
    have hσ : SubstEqv
        (((Subst.wk.cons (pr₁ (.var .z))).cons (pr₂ (.var .z))).comp
          (Subst.pair : Subst (.prod A B :: Γ) (B :: A :: Γ)))
        (Subst.id _) := by
      intro D x
      match x with
      | .z =>
        simp only [Subst.pair, tmnorm]
        exact Eqv.pr₂_pair (.var _) (.var _)
      | .s .z =>
        simp only [Subst.pair, tmnorm]
        exact Eqv.pr₁_pair (.var _) (.var _)
      | .s (.s x) =>
        simp only [Subst.pair, tmnorm]
        exact .refl _
    have h' := Eqv.subst_congr_right c hσ
    rwa [subst_id] at h'
  rw [e₁] at h
  exact (Eqv.letpair_congr (.refl _) e₂).symm.trans h

end Eqv

end SSA
