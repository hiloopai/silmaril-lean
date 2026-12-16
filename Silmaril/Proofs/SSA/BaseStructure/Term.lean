module

public import Silmaril.SSA.BaseStructure.Defs

/-!
# Substitutions on base terms

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

/-- A renaming is a substitution. -/
theorem subst_ofRen {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} (t : RTm I Γ l P) (ρ : Ren Γ Δ) :
    t.subst (Subst.ofRen ρ) = t.ren ρ := by
  induction t generalizing Δ <;>
    simp_all [RTm.subst, RTm.ren, Subst.lift_ofRen, Tm.subst_ofRen, Assn.substS_ofRen]

/-- Substitutions compose. -/
theorem subst_subst {Γ Δ Θ : Ctx S} {l : S.LTy} {P : S.CTy} (t : RTm I Γ l P) (σ : Subst Γ Δ)
    (τ : Subst Δ Θ) : (t.subst σ).subst τ = t.subst (σ.comp τ) := by
  induction t generalizing Δ Θ <;>
    simp_all [RTm.subst, Subst.lift_comp, Tm.subst_subst, Assn.substS_substS]

/-- Weakening as a substitution. -/
theorem wk_eq_subst {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : RTm I Γ l P) :
    t.wk (A := A) = t.subst (Subst.ofRen Ren.wk) :=
  (subst_ofRen t Ren.wk).symm

/-- `t.wk[σ↑] = t[σ].wk` -/
theorem subst_wk {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : RTm I Γ l P)
    (σ : Subst Γ Δ) : (t.wk (A := A)).subst σ.lift = (t.subst σ).wk := by
  rw [wk_eq_subst, wk_eq_subst, subst_subst, subst_subst]
  congr 1
  funext B x
  show ((σ x).wk : Tm S .pure (A :: Δ) B).up = (σ x).subst (Subst.ofRen Ren.wk)
  rw [Tm.up_pure, Tm.subst_ofRen]

/-- Substitution for the stoup commutes with a substitution of values. -/
theorem ssubst_subst {Γ Δ : Ctx S} {l₀ l : S.LTy} {P : S.CTy} (u : RTm I Γ l P)
    (θ : RTm I Γ l₀ (.lab l)) (σ : Subst Γ Δ) :
    (u.ssubst θ).subst σ = (u.subst σ).ssubst (θ.subst σ) := by
  induction u generalizing Δ l₀ <;> simp_all [RTm.ssubst, RTm.subst, subst_wk]

/-- Substitution for the stoup commutes with weakening. -/
theorem ssubst_wk {Γ : Ctx S} {l₀ l : S.LTy} {P : S.CTy} {A : S.Ty} (u : RTm I Γ l P)
    (θ : RTm I Γ l₀ (.lab l)) : (u.ssubst θ).wk (A := A) = u.wk.ssubst θ.wk := by
  rw [wk_eq_subst, wk_eq_subst, wk_eq_subst, ssubst_subst]

/-- Substitution commutes with a single substitution. -/
theorem subst_subst₁ {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (r : RTm I (A :: Γ) l P)
    (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (r.subst₁ v).subst σ = (r.subst σ.lift).subst₁ (v.subst σ) := by
  simp only [RTm.subst₁, subst_subst, Subst.cons_comp, Subst.id_comp, Subst.lift_comp_cons,
    Subst.comp_id]

/-- Substitution commutes with a substitution for two variables. -/
theorem subst_subst₂ {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : RTm I (B :: A :: Γ) l P) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) (σ : Subst Γ Δ) :
    (r.subst₂ v w).subst σ = (r.subst σ.lift.lift).subst₂ (v.subst σ) (w.subst σ) := by
  simp only [RTm.subst₂, subst_subst, Subst.cons_comp, Subst.id_comp, Subst.lift_comp_cons,
    Subst.comp_id]

/-- Substitution commutes with `substTop`. -/
theorem subst_substTop {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A A' : S.Ty}
    (r : RTm I (A' :: Γ) l P) (h : Tm S .pure (A :: Γ) A') (σ : Subst Γ Δ) :
    (r.substTop h).subst σ.lift = (r.subst σ.lift).substTop (h.subst σ.lift) := by
  simp only [RTm.substTop, subst_subst, Subst.lift_comp_cons, Subst.cons_comp]
  congr 2
  funext C x
  simp only [Subst.comp, Subst.wk, Subst.lift, Tm.subst, Tm.up_pure, Tm.subst_wk_eq]

/-- Substitution commutes with the substitution of a pair of variables for a variable. -/
theorem subst_pair {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : RTm I (.prod A B :: Γ) l P) (σ : Subst Γ Δ) :
    (r.subst Subst.pair).subst σ.lift.lift = (r.subst σ.lift).subst Subst.pair := by
  simp only [subst_subst, Subst.pair, Subst.cons_comp, Subst.lift_comp_cons]
  congr 2
  · funext C x
    show ((σ x).wk.wk : Tm S .pure (B :: A :: Δ) C).up = (σ x).subst Subst.wk₂
    rw [Tm.up_pure, ← Tm.subst_wk_eq, ← Tm.subst_wk_eq, Tm.subst_subst]
    congr 1
    funext D y
    simp [Subst.comp, Subst.wk, Subst.wk₂, Tm.subst]
  · simp [Tm.subst, Subst.lift]
    rfl

theorem subst_ren_swap {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : RTm I (B :: A :: Γ) l P) (σ : Subst Γ Δ) :
    (r.ren Ren.swap).subst σ.lift.lift = (r.subst σ.lift.lift).ren Ren.swap := by
  rw [← subst_ofRen, ← subst_ofRen, subst_subst, subst_subst,
    Subst.swap_comp_lift]

theorem subst_ren_wk_lift {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : RTm I (B :: Γ) l P) (σ : Subst Γ Δ) :
    (r.ren (Ren.wk (A := A)).lift).subst σ.lift.lift = (r.subst σ.lift).ren Ren.wk.lift := by
  rw [← subst_ofRen, ← subst_ofRen, subst_subst, subst_subst,
    Subst.wk_lift_comp_lift]

theorem subst_havoc {Γ Δ : Ctx S} {l : S.LTy} (Q : Assn I Γ) (r : RTm I Γ l .reg)
    (σ : Subst Γ Δ) : (RTm.havoc Q r).subst σ = RTm.havoc (Q.substS σ) (r.subst σ) := by
  simp only [RTm.havoc, RTm.subst, csubst, subst_wk]

/-- Composition on label assertions, including their bound parameter. -/
theorem subst_type_comp {Δ Θ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (σ : Subst Γ Δ)
    (τ : Subst Δ Θ) : (L.substS σ).substS τ = L.substS (σ.comp τ) := by
  induction L <;> simp [csubst, Assn.substS_substS, Subst.lift_comp, *]

theorem subst_set {Δ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (σ : Subst Γ Δ) (φ : Fx) :
    (L.set φ).substS σ = (L.substS σ).set φ := by
  induction L <;> simp [csubst, LTyR.set, *]

theorem subst_set_eq {Δ : Ctx S} {l : S.LTy} {L L' : LTyR I Γ l} {φ : Fx}
    (h : L.set φ = L'.set φ) (σ : Subst Γ Δ) : (L.substS σ).set φ = (L'.substS σ).set φ := by
  rw [← subst_set, ← subst_set, h]

end SSA.BaseStructure.Proofs
