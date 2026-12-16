module

public import Silmaril.SSA.IndexedConcurrent.Binding
public import Silmaril.SSA.Krishnaswami.Conc.MetaTerm.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaEff.Thms

/-!
# Substitution through residual case binders

The refined lemmas extend the argument of Neel Krishnaswami's
`lean/SSA/Conc/MetaTerm.lean` to `par` and its two value binders.
-/

public section

namespace Silmaril.Proofs.SSA.IndexedConcurrent

open _root_.SSA _root_.SSA.Ref _root_.SSA.Indexed

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

variable {Γ Δ Ξ : Ctx S} {l k : S.LTy} {p : S.CTy} {a b : S.Ty}

theorem r_ofRen (t : RTm I Γ l p) (ρ : Ren Γ Δ) :
    t.subst (Subst.ofRen ρ) = t.ren ρ := by
  induction t generalizing Δ <;>
    simp_all [RTm.subst, RTm.ren, Subst.lift_ofRen, Tm.subst_ofRen, Assn.substS_ofRen]

theorem r_comp (t : RTm I Γ l p) (σ : Subst Γ Δ) (τ : Subst Δ Ξ) :
    (t.subst σ).subst τ = t.subst (σ.comp τ) := by
  induction t generalizing Δ Ξ <;>
    simp_all [RTm.subst, Subst.lift_comp, Tm.subst_subst, Assn.substS_substS]

theorem r_wk (t : RTm I Γ l p) (σ : Subst Γ Δ) :
    (t.wk (A := a)).subst σ.lift = (t.subst σ).wk := by
  simp only [RTm.wk, ← r_ofRen, r_comp, Ref.Subst.wk_comp_lift]

theorem r_stoup (t : RTm I Γ l p) (θ : RTm I Γ k (.lab l)) (σ : Subst Γ Δ) :
    (t.ssubst θ).subst σ = (t.subst σ).ssubst (θ.subst σ) := by
  induction t generalizing Δ k <;> simp_all [RTm.ssubst, RTm.subst, r_wk]

/-- Inserting a residual sum below the newest variable commutes with
substitution on the original context. -/
theorem residual (σ : Subst Γ Δ) :
    ((Subst.wk (A := b)).lift (A := a)).comp σ.lift.lift = σ.lift.comp Subst.wk.lift := by
  rw [← Subst.lift_comp, ← Subst.lift_comp, Subst.wk_eq_ofRen, Subst.wk_eq_ofRen,
    Ref.Subst.wk_comp_lift]

namespace RControl

open RArity

theorem arms_subst (x : RTm I (a :: Γ) l .reg) (y : RTm I (b :: Γ) l .reg) (σ : Subst Γ Δ) :
    (arms x y).subst σ.lift = arms (x.subst σ.lift) (y.subst σ.lift) := by
  simp only [arms, RTm.subst, r_comp, residual, Tm.subst, Subst.lift, Tm.up]

theorem arms_ssubst (x : RTm I (a :: Γ) l .reg) (y : RTm I (b :: Γ) l .reg)
    (θ : RTm I Γ k (.lab l)) :
    (arms x y).ssubst θ.wk = arms (x.ssubst θ.wk) (y.ssubst θ.wk) := by
  simp only [arms, RTm.ssubst, r_stoup, r_wk, Subst.wk_eq_ofRen, r_ofRen]

end RControl

namespace CControl

open CArity

theorem arms_subst (x : CTm T (a :: Γ) l .reg) (y : CTm T (b :: Γ) l .reg) (σ : Subst Γ Δ) :
    (arms x y).subst σ.lift = arms (x.subst σ.lift) (y.subst σ.lift) := by
  simp only [arms, CTm.subst, CTm.subst_subst, residual, Tm.subst, Subst.lift, Tm.up]

theorem arms_ssubst (x : CTm T (a :: Γ) l .reg) (y : CTm T (b :: Γ) l .reg)
    (θ : CTm T Γ k (.lab l)) :
    (arms x y).ssubst θ.wk = arms (x.ssubst θ.wk) (y.ssubst θ.wk) := by
  simp only [arms, CTm.ssubst, CTm.ssubst_subst, CTm.subst_wk, Subst.wk_eq_ofRen, CTm.subst_ofRen]

end CControl

end Silmaril.Proofs.SSA.IndexedConcurrent
