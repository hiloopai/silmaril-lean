module

public import Silmaril.SSA.Krishnaswami.EEC.SubstLemmas.Defs
import Silmaril.Proofs.SSA.Krishnaswami.EEC.SubstLemmas

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/SubstLemmas.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section


namespace SSA

namespace EEC

variable {S : Sig}

/-- Renaming by the identity. -/
theorem Val.ren_id : ∀ {Γ : Ctx S}  {A : VTy S.Base} (v : Val S Γ A),
    v.ren (Ren.id Γ) = v :=
  @Val.proof_ren_id S
/-- Renaming by the identity. -/
theorem Cmp.ren_id : ∀ {Γ : Ctx S}  {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P),
    t.ren (Ren.id Γ) = t :=
  @Cmp.proof_ren_id S

/-- Renaming twice is renaming by the composite. -/
theorem Val.ren_ren : ∀ {Γ : Ctx S} {Γ' Γ'' : Ctx S} (ρ : Ren Γ Γ') (ρ' : Ren Γ' Γ'') {A : VTy S.Base} (v : Val S Γ A),
    (v.ren ρ).ren ρ' = v.ren (ρ.comp ρ') :=
  @Val.proof_ren_ren S
/-- Renaming twice is renaming by the composite. -/
theorem Cmp.ren_ren : ∀ {Γ : Ctx S} {Γ' Γ'' : Ctx S} (ρ : Ren Γ Γ') (ρ' : Ren Γ' Γ'') {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P),
    (t.ren ρ).ren ρ' = t.ren (ρ.comp ρ') :=
  @Cmp.proof_ren_ren S

/-! ## Substitution and renaming -/

theorem Ren.lift_thenSubst {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ')
    (σ : Subst Γ' Γ'') : (ρ.thenSubst σ).lift (A := A) = ρ.lift.thenSubst σ.lift :=
  Ren.proof_lift_thenSubst ρ σ

/-- Substituting into a renamed term. -/
theorem Val.subst_ren : ∀ {Γ : Ctx S} {Γ' Γ'' : Ctx S} (ρ : Ren Γ Γ') (σ : Subst Γ' Γ'') {A : VTy S.Base} (v : Val S Γ A),
    (v.ren ρ).subst σ = v.subst (ρ.thenSubst σ) :=
  @Val.proof_subst_ren S
/-- Substituting into a renamed term. -/
theorem Cmp.subst_ren : ∀ {Γ : Ctx S} {Γ' Γ'' : Ctx S} (ρ : Ren Γ Γ') (σ : Subst Γ' Γ'') {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P),
    (t.ren ρ).subst σ = t.subst (ρ.thenSubst σ) :=
  @Cmp.proof_subst_ren S

theorem Subst.lift_thenRen {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ')
    (ρ : Ren Γ' Γ'') : (σ.thenRen ρ).lift (A := A) = σ.lift.thenRen ρ.lift :=
  Subst.proof_lift_thenRen σ ρ

/-- Renaming a substituted term. -/
theorem Val.ren_subst : ∀ {Γ : Ctx S} {Γ' Γ'' : Ctx S} (σ : Subst Γ Γ') (ρ : Ren Γ' Γ'') {A : VTy S.Base} (v : Val S Γ A),
    (v.subst σ).ren ρ = v.subst (σ.thenRen ρ) :=
  @Val.proof_ren_subst S
/-- Renaming a substituted term. -/
theorem Cmp.ren_subst : ∀ {Γ : Ctx S} {Γ' Γ'' : Ctx S} (σ : Subst Γ Γ') (ρ : Ren Γ' Γ'') {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P),
    (t.subst σ).ren ρ = t.subst (σ.thenRen ρ) :=
  @Cmp.proof_ren_subst S

/-! ## Substitution is functorial -/

theorem Subst.lift_comp {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ')
    (τ : Subst Γ' Γ'') : (σ.comp τ).lift (A := A) = σ.lift.comp τ.lift :=
  Subst.proof_lift_comp σ τ

/-- Substituting twice is substituting the composite. -/
theorem Val.subst_subst : ∀ {Γ : Ctx S} {Γ' Γ'' : Ctx S} (σ : Subst Γ Γ') (τ : Subst Γ' Γ'') {A : VTy S.Base} (v : Val S Γ A),
    (v.subst σ).subst τ = v.subst (σ.comp τ) :=
  @Val.proof_subst_subst S
/-- Substituting twice is substituting the composite. -/
theorem Cmp.subst_subst : ∀ {Γ : Ctx S} {Γ' Γ'' : Ctx S} (σ : Subst Γ Γ') (τ : Subst Γ' Γ'') {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P),
    (t.subst σ).subst τ = t.subst (σ.comp τ) :=
  @Cmp.proof_subst_subst S

theorem Subst.lift_id {Γ : Ctx S} {A : VTy S.Base} :
    (Subst.id Γ).lift (A := A) = Subst.id (A :: Γ) :=
  Subst.proof_lift_id

/-- Substituting the identity. -/
theorem Val.subst_id : ∀ {Γ : Ctx S}  {A : VTy S.Base} (v : Val S Γ A),
    v.subst (Subst.id Γ) = v :=
  @Val.proof_subst_id S
/-- Substituting the identity. -/
theorem Cmp.subst_id : ∀ {Γ : Ctx S}  {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P),
    t.subst (Subst.id Γ) = t :=
  @Cmp.proof_subst_id S

/-! ## Weakening -/

/-- A renaming is a substitution of variables. -/
theorem Val.ren_eq_subst {Γ Γ' : Ctx S} {C : VTy S.Base} (ρ : Ren Γ Γ') (e : Val S (Γ) C) :
    e.ren ρ = e.subst (Subst.ofRen ρ) :=
  Val.proof_ren_eq_subst ρ e

theorem Val.subst_ofRen {Γ Γ' : Ctx S} {C : VTy S.Base} (ρ : Ren Γ Γ') (e : Val S (Γ) C) :
    e.subst (Subst.ofRen ρ) = e.ren ρ := (Val.ren_eq_subst ρ e).symm

theorem Val.subst_wk {Γ : Ctx S} {A : VTy S.Base} {C : VTy S.Base} (e : Val S (Γ) C) :
    e.subst (Subst.wk (A := A)) = e.wk :=
  Val.proof_subst_wk e

/-- Weakening twice. -/
theorem Val.wk_wk {Γ : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (Γ) C) :
    (e.wk (B := A)).wk (B := B) = e.ren (Ren.wk.comp Ren.wk) := Val.ren_ren _ _ e

/-- Substituting into a weakened term discards the value for the new variable. -/
theorem Val.wk_subst_cons {Γ Γ' : Ctx S} {A : VTy S.Base} {C : VTy S.Base} (e : Val S (Γ) C) (σ : Subst Γ Γ')
    (v : Val S Γ' A) : e.wk.subst (σ.cons v) = e.subst σ :=
  Val.proof_wk_subst_cons e σ v

/-- Weakening then substituting for the new variable is the identity. -/
theorem Val.wk_subst₁ {Γ : Ctx S} {A : VTy S.Base} {C : VTy S.Base} (e : Val S (Γ) C) (v : Val S Γ A) :
    e.wk.subst₁ v = e :=
  Val.proof_wk_subst₁ e v

/-- Weakening commutes with renaming. -/
theorem Val.wk_ren_lift {Γ Γ' : Ctx S} {A : VTy S.Base} {C : VTy S.Base} (e : Val S (Γ) C) (ρ : Ren Γ Γ') :
    e.wk.ren (ρ.lift (A := A)) = (e.ren ρ).wk :=
  (Val.ren_ren Ren.wk ρ.lift e).trans (Val.ren_ren ρ Ren.wk e).symm

/-- Weakening commutes with substitution. -/
theorem Val.wk_subst_lift {Γ Γ' : Ctx S} {A : VTy S.Base} {C : VTy S.Base} (e : Val S (Γ) C) (σ : Subst Γ Γ') :
    e.wk.subst (σ.lift (A := A)) = (e.subst σ).wk :=
  (Val.subst_ren Ren.wk σ.lift e).trans (Val.ren_subst σ Ren.wk e).symm

/-- Weakening by two variables commutes with renaming. -/
theorem Val.wk₂_ren_lift {Γ Γ' : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (Γ) C) (ρ : Ren Γ Γ') :
    (e.ren (Ren.wk.comp Ren.wk)).ren ((ρ.lift (A := A)).lift (A := B)) =
      (e.ren ρ).ren (Ren.wk.comp Ren.wk) :=
  (Val.ren_ren (Ren.wk.comp Ren.wk) ρ.lift.lift e).trans
    (Val.ren_ren ρ (Ren.wk.comp Ren.wk) e).symm

/-- A renaming is a substitution of variables. -/
theorem Cmp.ren_eq_subst {Γ Γ' : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (ρ : Ren Γ Γ') (e : Cmp S (Γ) Δ P) :
    e.ren ρ = e.subst (Subst.ofRen ρ) :=
  (Cmp.subst_id _).symm.trans (Cmp.subst_ren ρ (Subst.id _) e)

theorem Cmp.subst_ofRen {Γ Γ' : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (ρ : Ren Γ Γ') (e : Cmp S (Γ) Δ P) :
    e.subst (Subst.ofRen ρ) = e.ren ρ := (Cmp.ren_eq_subst ρ e).symm

theorem Cmp.subst_wk {Γ : Ctx S} {A : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (Γ) Δ P) :
    e.subst (Subst.wk (A := A)) = e.wk := (Cmp.ren_eq_subst Ren.wk e).symm

/-- Weakening twice. -/
theorem Cmp.wk_wk {Γ : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (Γ) Δ P) :
    (e.wk (B := A)).wk (B := B) = e.ren (Ren.wk.comp Ren.wk) := Cmp.ren_ren _ _ e

/-- Substituting into a weakened term discards the value for the new variable. -/
theorem Cmp.wk_subst_cons {Γ Γ' : Ctx S} {A : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (Γ) Δ P) (σ : Subst Γ Γ')
    (v : Val S Γ' A) : e.wk.subst (σ.cons v) = e.subst σ :=
  Cmp.subst_ren Ren.wk (σ.cons v) e

/-- Weakening then substituting for the new variable is the identity. -/
theorem Cmp.wk_subst₁ {Γ : Ctx S} {A : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (Γ) Δ P) (v : Val S Γ A) :
    e.wk.subst₁ v = e :=
  (Cmp.wk_subst_cons e _ v).trans (Cmp.subst_id e)

/-- Weakening commutes with renaming. -/
theorem Cmp.wk_ren_lift {Γ Γ' : Ctx S} {A : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (Γ) Δ P) (ρ : Ren Γ Γ') :
    e.wk.ren (ρ.lift (A := A)) = (e.ren ρ).wk :=
  Cmp.proof_wk_ren_lift e ρ

/-- Weakening commutes with substitution. -/
theorem Cmp.wk_subst_lift {Γ Γ' : Ctx S} {A : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (Γ) Δ P) (σ : Subst Γ Γ') :
    e.wk.subst (σ.lift (A := A)) = (e.subst σ).wk :=
  Cmp.proof_wk_subst_lift e σ

/-- Weakening by two variables commutes with renaming. -/
theorem Cmp.wk₂_ren_lift {Γ Γ' : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (Γ) Δ P) (ρ : Ren Γ Γ') :
    (e.ren (Ren.wk.comp Ren.wk)).ren ((ρ.lift (A := A)).lift (A := B)) =
      (e.ren ρ).ren (Ren.wk.comp Ren.wk) :=
  Cmp.proof_wk₂_ren_lift e ρ

/-- Lifting twice and then looking two variables up is weakening twice. -/
theorem Subst.wk₂_thenSubst_lift_lift {Γ Γ' : Ctx S} {A B : VTy S.Base} (σ : Subst Γ Γ') :
    (Ren.wk.comp Ren.wk).thenSubst ((σ.lift (A := A)).lift (A := B)) =
      σ.thenRen (Ren.wk.comp Ren.wk) :=
  Subst.proof_wk₂_thenSubst_lift_lift σ

/-- Weakening by two variables commutes with substitution. -/
theorem Val.wk₂_subst_lift {Γ Γ' : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (Γ) C) (σ : Subst Γ Γ') :
    (e.ren (Ren.wk.comp Ren.wk)).subst ((σ.lift (A := A)).lift (A := B)) =
      (e.subst σ).ren (Ren.wk.comp Ren.wk) := by
  rw [Val.subst_ren, Val.ren_subst, Subst.wk₂_thenSubst_lift_lift]

/-- Weakening under one binder commutes with renaming. -/
theorem Val.wk₁_ren {Γ Γ' : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (A :: Γ) C) (ρ : Ren Γ Γ') :
    e.wk₁.ren (ρ.lift (A := B)).lift = (e.ren ρ.lift).wk₁ := by
  show (e.ren _).ren _ = (e.ren _).ren _
  rw [Val.ren_ren, Val.ren_ren, ← Ren.lift_comp, ← Ren.lift_comp]; rfl

/-- Weakening under one binder commutes with substitution. -/
theorem Val.wk₁_subst {Γ Γ' : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (A :: Γ) C) (σ : Subst Γ Γ') :
    e.wk₁.subst (σ.lift (A := B)).lift = (e.subst σ.lift).wk₁ := by
  show (e.ren _).subst _ = (e.subst _).ren _
  rw [Val.subst_ren, Val.ren_subst, ← Ren.lift_thenSubst, ← Subst.lift_thenRen]; rfl

/-- Weakening by two variables under one binder commutes with renaming. -/
theorem Val.wk₁₂_ren {Γ Γ' : Ctx S} {A B B' : VTy S.Base} {C : VTy S.Base} (e : Val S (A :: Γ) C) (ρ : Ren Γ Γ') :
    e.wk₁₂.ren ((ρ.lift (A := B)).lift (A := B')).lift = (e.ren ρ.lift).wk₁₂ := by
  show (e.ren _).ren _ = (e.ren _).ren _
  rw [Val.ren_ren, Val.ren_ren, ← Ren.lift_comp, ← Ren.lift_comp]; rfl

/-- Weakening by two variables under one binder commutes with substitution. -/
theorem Val.wk₁₂_subst {Γ Γ' : Ctx S} {A B B' : VTy S.Base} {C : VTy S.Base} (e : Val S (A :: Γ) C)
    (σ : Subst Γ Γ') :
    e.wk₁₂.subst ((σ.lift (A := B)).lift (A := B')).lift = (e.subst σ.lift).wk₁₂ := by
  show (e.ren _).subst _ = (e.subst _).ren _
  rw [Val.subst_ren, Val.ren_subst, ← Ren.lift_thenSubst, ← Subst.lift_thenRen,
    Subst.wk₂_thenSubst_lift_lift]

/-- Substituting under one binder into a term weakened under that binder. -/
theorem Val.wk₁_subst_cons_lift {Γ Γ' : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (A :: Γ) C)
    (σ : Subst Γ Γ') (v : Val S Γ' B) : e.wk₁.subst (σ.cons v).lift = e.subst σ.lift := by
  show (e.ren _).subst _ = _
  rw [Val.subst_ren, ← Ren.lift_thenSubst]; rfl

/-- The same under two binders. -/
theorem Val.wk₁₁_subst_cons_lift {Γ Γ' : Ctx S} {A A' B : VTy S.Base} {C : VTy S.Base}
    (e : Val S (A' :: A :: Γ) C) (σ : Subst Γ Γ') (v : Val S Γ' B) :
    (e.ren Ren.wk.lift.lift).subst (σ.cons v).lift.lift = e.subst σ.lift.lift := by
  rw [Val.subst_ren, ← Ren.lift_thenSubst, ← Ren.lift_thenSubst]; rfl

/-- `e` weakened under its binder, with the two copies of the variable identified, is `e`. -/
theorem Val.wk₁_subst₁_var {Γ : Ctx S} {A : VTy S.Base} {C : VTy S.Base} (e : Val S (A :: Γ) C) :
    e.wk₁.subst₁ (.var .z) = e :=
  Val.proof_wk₁_subst₁_var e

/-- Weakening by two variables commutes with substitution. -/
theorem Cmp.wk₂_subst_lift {Γ Γ' : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (Γ) Δ P) (σ : Subst Γ Γ') :
    (e.ren (Ren.wk.comp Ren.wk)).subst ((σ.lift (A := A)).lift (A := B)) =
      (e.subst σ).ren (Ren.wk.comp Ren.wk) :=
  Cmp.proof_wk₂_subst_lift e σ

/-- Weakening under one binder commutes with renaming. -/
theorem Cmp.wk₁_ren {Γ Γ' : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (A :: Γ) Δ P) (ρ : Ren Γ Γ') :
    e.wk₁.ren (ρ.lift (A := B)).lift = (e.ren ρ.lift).wk₁ := by
  show (e.ren _).ren _ = (e.ren _).ren _
  rw [Cmp.ren_ren, Cmp.ren_ren, ← Ren.lift_comp, ← Ren.lift_comp]; rfl

/-- Weakening under one binder commutes with substitution. -/
theorem Cmp.wk₁_subst {Γ Γ' : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (A :: Γ) Δ P) (σ : Subst Γ Γ') :
    e.wk₁.subst (σ.lift (A := B)).lift = (e.subst σ.lift).wk₁ := by
  show (e.ren _).subst _ = (e.subst _).ren _
  rw [Cmp.subst_ren, Cmp.ren_subst, ← Ren.lift_thenSubst, ← Subst.lift_thenRen]; rfl

/-- Weakening by two variables under one binder commutes with renaming. -/
theorem Cmp.wk₁₂_ren {Γ Γ' : Ctx S} {A B B' : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (A :: Γ) Δ P) (ρ : Ren Γ Γ') :
    e.wk₁₂.ren ((ρ.lift (A := B)).lift (A := B')).lift = (e.ren ρ.lift).wk₁₂ := by
  show (e.ren _).ren _ = (e.ren _).ren _
  rw [Cmp.ren_ren, Cmp.ren_ren, ← Ren.lift_comp, ← Ren.lift_comp]; rfl

/-- Weakening by two variables under one binder commutes with substitution. -/
theorem Cmp.wk₁₂_subst {Γ Γ' : Ctx S} {A B B' : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (A :: Γ) Δ P)
    (σ : Subst Γ Γ') :
    e.wk₁₂.subst ((σ.lift (A := B)).lift (A := B')).lift = (e.subst σ.lift).wk₁₂ := by
  show (e.ren _).subst _ = (e.subst _).ren _
  rw [Cmp.subst_ren, Cmp.ren_subst, ← Ren.lift_thenSubst, ← Subst.lift_thenRen,
    Subst.wk₂_thenSubst_lift_lift]

/-- Substituting under one binder into a term weakened under that binder. -/
theorem Cmp.wk₁_subst_cons_lift {Γ Γ' : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (A :: Γ) Δ P)
    (σ : Subst Γ Γ') (v : Val S Γ' B) : e.wk₁.subst (σ.cons v).lift = e.subst σ.lift := by
  show (e.ren _).subst _ = _
  rw [Cmp.subst_ren, ← Ren.lift_thenSubst]; rfl

/-- The same under two binders. -/
theorem Cmp.wk₁₁_subst_cons_lift {Γ Γ' : Ctx S} {A A' B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base}
    (e : Cmp S (A' :: A :: Γ) Δ P) (σ : Subst Γ Γ') (v : Val S Γ' B) :
    (e.ren Ren.wk.lift.lift).subst (σ.cons v).lift.lift = e.subst σ.lift.lift := by
  rw [Cmp.subst_ren, ← Ren.lift_thenSubst, ← Ren.lift_thenSubst]; rfl

/-- `e` weakened under its binder, with the two copies of the variable identified, is `e`. -/
theorem Cmp.wk₁_subst₁_var {Γ : Ctx S} {A : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (A :: Γ) Δ P) :
    e.wk₁.subst₁ (.var .z) = e :=
  Cmp.proof_wk₁_subst₁_var e

/-! ## Identities between substitutions -/

theorem Subst.ofRen_lift {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') :
    (Subst.ofRen ρ).lift (A := A) = Subst.ofRen ρ.lift := by
  funext B x; cases x <;> rfl

theorem Subst.ofRen_id {Γ : Ctx S} : Subst.ofRen (Ren.id Γ) = Subst.id Γ := rfl

theorem Subst.ofRen_wk {Γ : Ctx S} {A : VTy S.Base} :
    Subst.ofRen (Ren.wk (Γ := Γ) (A := A)) = Subst.wk := rfl

theorem Subst.id_comp {Γ Γ' : Ctx S} (σ : Subst Γ Γ') : (Subst.id Γ).comp σ = σ := rfl

theorem Subst.comp_id {Γ Γ' : Ctx S} (σ : Subst Γ Γ') : σ.comp (Subst.id Γ') = σ := by
  funext A x; exact Val.subst_id (σ x)

theorem Subst.comp_assoc {Γ₁ Γ₂ Γ₃ Γ₄ : Ctx S} (σ : Subst Γ₁ Γ₂) (τ : Subst Γ₂ Γ₃)
    (υ : Subst Γ₃ Γ₄) : (σ.comp τ).comp υ = σ.comp (τ.comp υ) := by
  funext A x; exact Val.subst_subst τ υ (σ x)

@[simp] theorem Subst.tail_apply {Γ Γ' : Ctx S} {A B : VTy S.Base} (σ : Subst (A :: Γ) Γ')
    (x : Var Γ B) : σ.tail x = σ (.s x) :=
  Subst.proof_tail_apply σ x

/-- A substitution out of an extended context is the `cons` of its two parts. -/
theorem Subst.cons_tail {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst (A :: Γ) Γ') :
    σ.tail.cons (σ .z) = σ := by
  funext B x; cases x <;> rfl

/-- A substitution out of the empty context is a renaming. -/
theorem Subst.eq_ofRen_nil {Γ : Ctx S} (σ : Subst [] Γ) : σ = Subst.ofRen Ren.nil := by
  funext A x; cases x

theorem Subst.wk_cons_var {Γ : Ctx S} {A : VTy S.Base} :
    (Subst.wk (Γ := Γ) (A := A)).cons (.var .z) = Subst.id (A :: Γ) := by
  funext B x; cases x <;> rfl

theorem Subst.cons_comp {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') (v : Val S Γ' A)
    (τ : Subst Γ' Γ'') : (σ.cons v).comp τ = (σ.comp τ).cons (v.subst τ) := by
  funext B x; cases x <;> rfl

theorem Subst.cons_thenRen {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') (v : Val S Γ' A)
    (ρ : Ren Γ' Γ'') : (σ.cons v).thenRen ρ = (σ.thenRen ρ).cons (v.ren ρ) := by
  funext B x; cases x <;> rfl

theorem Ren.wk_thenSubst_cons {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') (v : Val S Γ' A) :
    Ren.wk.thenSubst (σ.cons v) = σ := rfl

theorem Ren.lift_thenSubst_cons {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ')
    (σ : Subst Γ' Γ'') (v : Val S Γ'' A) :
    ρ.lift.thenSubst (σ.cons v) = (ρ.thenSubst σ).cons v := by
  funext B x; cases x <;> rfl

theorem Subst.lift_comp_cons {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ')
    (τ : Subst Γ' Γ'') (v : Val S Γ'' A) : σ.lift.comp (τ.cons v) = (σ.comp τ).cons v :=
  Subst.proof_lift_comp_cons σ τ v

/-- The substitution underlying `subst₁_subst`. -/
theorem Subst.id_cons_comp {Γ Γ' : Ctx S} {A : VTy S.Base} (v : Val S Γ A) (σ : Subst Γ Γ') :
    ((Subst.id Γ).cons v).comp σ = σ.lift.comp ((Subst.id Γ').cons (v.subst σ)) := by
  rw [Subst.lift_comp_cons, Subst.comp_id, Subst.cons_comp, Subst.id_comp]

/-- The substitution underlying `subst₁_ren`. -/
theorem Subst.id_cons_thenRen {Γ Γ' : Ctx S} {A : VTy S.Base} (v : Val S Γ A) (ρ : Ren Γ Γ') :
    ((Subst.id Γ).cons v).thenRen ρ = ρ.lift.thenSubst ((Subst.id Γ').cons (v.ren ρ)) := by
  funext B x; cases x <;> rfl

/-- The substitution underlying `subst₂_subst`. -/
theorem Subst.id_cons_cons_comp {Γ Γ' : Ctx S} {A B : VTy S.Base} (v : Val S Γ A)
    (w : Val S Γ B) (σ : Subst Γ Γ') :
    (((Subst.id Γ).cons v).cons w).comp σ =
      σ.lift.lift.comp (((Subst.id Γ').cons (v.subst σ)).cons (w.subst σ)) := by
  rw [Subst.lift_comp_cons, Subst.lift_comp_cons, Subst.comp_id, Subst.cons_comp, Subst.cons_comp,
    Subst.id_comp]

/-- The substitution underlying `subst₂_ren`. -/
theorem Subst.id_cons_cons_thenRen {Γ Γ' : Ctx S} {A B : VTy S.Base} (v : Val S Γ A)
    (w : Val S Γ B) (ρ : Ren Γ Γ') :
    (((Subst.id Γ).cons v).cons w).thenRen ρ =
      ρ.lift.lift.thenSubst (((Subst.id Γ').cons (v.ren ρ)).cons (w.ren ρ)) :=
  Subst.proof_id_cons_cons_thenRen v w ρ

/-- The substitution underlying `substTop_subst`. -/
theorem Subst.wk_cons_comp_lift {Γ Γ' : Ctx S} {A B : VTy S.Base} (h : Val S (B :: Γ) A)
    (σ : Subst Γ Γ') :
    (Subst.wk.cons h).comp σ.lift = σ.lift.comp (Subst.wk.cons (h.subst σ.lift)) :=
  Subst.proof_wk_cons_comp_lift h σ

/-- The substitution underlying `substTop_ren`. -/
theorem Subst.wk_cons_thenRen_lift {Γ Γ' : Ctx S} {A B : VTy S.Base} (h : Val S (B :: Γ) A)
    (ρ : Ren Γ Γ') :
    (Subst.wk.cons h).thenRen ρ.lift = ρ.lift.thenSubst (Subst.wk.cons (h.ren ρ.lift)) := by
  funext C x; cases x <;> rfl

/-- The substitution underlying `subst_pair_subst`. -/
theorem Subst.pair_comp_lift_lift {Γ Γ' : Ctx S} {A B : VTy S.Base} (σ : Subst Γ Γ') :
    (Subst.pair (A := A) (B := B)).comp σ.lift.lift = σ.lift.comp Subst.pair :=
  Subst.proof_pair_comp_lift_lift σ

/-- The substitution underlying `subst_pair_ren`. -/
theorem Subst.pair_thenRen_lift_lift {Γ Γ' : Ctx S} {A B : VTy S.Base} (ρ : Ren Γ Γ') :
    (Subst.pair (A := A) (B := B)).thenRen ρ.lift.lift = ρ.lift.thenSubst Subst.pair := by
  funext C x; cases x <;> rfl

theorem Subst.wk_cons_comp_id_cons {Γ : Ctx S} {A B : VTy S.Base} (h : Val S (B :: Γ) A)
    (v : Val S Γ B) :
    (Subst.wk.cons h).comp ((Subst.id Γ).cons v) = (Subst.id Γ).cons (h.subst₁ v) := by
  funext C x; cases x <;> rfl

theorem Subst.pair_comp_id_cons_cons {Γ : Ctx S} {A B : VTy S.Base} (v : Val S Γ A)
    (w : Val S Γ B) :
    Subst.pair.comp (((Subst.id Γ).cons v).cons w) = (Subst.id Γ).cons (.pair v w) := by
  funext C x; cases x <;> rfl

theorem Subst.id_cons_cons_eq {Γ : Ctx S} {A B : VTy S.Base} (v : Val S Γ A) (w : Val S Γ B) :
    ((Subst.id Γ).cons v).cons w =
      ((Subst.id (A :: Γ)).cons w.wk).comp ((Subst.id Γ).cons v) :=
  Subst.proof_id_cons_cons_eq v w

/-! ## The single-variable substitutions of the rules -/

/-- Substituting under a binder and then for the bound variable. -/
theorem Val.subst_lift_subst_cons {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} {C : VTy S.Base} (e : Val S (A :: Γ) C)
    (σ : Subst Γ Γ') (τ : Subst Γ' Γ'') (v : Val S Γ'' A) :
    (e.subst σ.lift).subst (τ.cons v) = e.subst ((σ.comp τ).cons v) := by
  rw [Val.subst_subst, Subst.lift_comp_cons]

/-- Substituting under a binder and then for the bound variable. -/
theorem Val.subst_lift_subst₁ {Γ Γ' : Ctx S} {A : VTy S.Base} {C : VTy S.Base} (e : Val S (A :: Γ) C)
    (σ : Subst Γ Γ') (v : Val S Γ' A) : (e.subst σ.lift).subst₁ v = e.subst (σ.cons v) := by
  show (e.subst _).subst _ = _
  rw [Val.subst_lift_subst_cons, Subst.comp_id]

/-- Renaming under a binder and then substituting for the bound variable. -/
theorem Val.ren_lift_subst₁ {Γ Γ' : Ctx S} {A : VTy S.Base} {C : VTy S.Base} (e : Val S (A :: Γ) C)
    (ρ : Ren Γ Γ') (v : Val S Γ' A) :
    (e.ren ρ.lift).subst₁ v = e.subst ((Subst.ofRen ρ).cons v) := by
  show (e.ren _).subst _ = _
  rw [Val.subst_ren, Ren.lift_thenSubst_cons]; rfl

/-- `e[v/x]σ = (eσ)[vσ/x]`. -/
theorem Val.subst₁_subst {Γ Γ' : Ctx S} {A : VTy S.Base} {C : VTy S.Base} (e : Val S (A :: Γ) C) (v : Val S Γ A)
    (σ : Subst Γ Γ') : (e.subst₁ v).subst σ = (e.subst σ.lift).subst₁ (v.subst σ) := by
  show (e.subst _).subst _ = (e.subst _).subst _
  rw [Val.subst_subst, Val.subst_subst, Subst.id_cons_comp]

/-- `e[v/x]ρ = (eρ)[vρ/x]`. -/
theorem Val.subst₁_ren {Γ Γ' : Ctx S} {A : VTy S.Base} {C : VTy S.Base} (e : Val S (A :: Γ) C) (v : Val S Γ A)
    (ρ : Ren Γ Γ') : (e.subst₁ v).ren ρ = (e.ren ρ.lift).subst₁ (v.ren ρ) := by
  show (e.subst _).ren _ = (e.ren _).subst _
  rw [Val.ren_subst, Val.subst_ren, Subst.id_cons_thenRen]

/-- `e[v/x, w/y]σ = (eσ)[vσ/x, wσ/y]`. -/
theorem Val.subst₂_subst {Γ Γ' : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (B :: A :: Γ) C)
    (v : Val S Γ A) (w : Val S Γ B) (σ : Subst Γ Γ') :
    (e.subst₂ v w).subst σ = (e.subst σ.lift.lift).subst₂ (v.subst σ) (w.subst σ) := by
  show (e.subst _).subst _ = (e.subst _).subst _
  rw [Val.subst_subst, Val.subst_subst, Subst.id_cons_cons_comp]

/-- `e[v/x, w/y]ρ = (eρ)[vρ/x, wρ/y]`. -/
theorem Val.subst₂_ren {Γ Γ' : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (B :: A :: Γ) C)
    (v : Val S Γ A) (w : Val S Γ B) (ρ : Ren Γ Γ') :
    (e.subst₂ v w).ren ρ = (e.ren ρ.lift.lift).subst₂ (v.ren ρ) (w.ren ρ) := by
  show (e.subst _).ren _ = (e.ren _).subst _
  rw [Val.ren_subst, Val.subst_ren, Subst.id_cons_cons_thenRen]

/-- `subst₂` is two single substitutions. -/
theorem Val.subst₂_eq {Γ : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (B :: A :: Γ) C)
    (v : Val S Γ A) (w : Val S Γ B) : e.subst₂ v w = (e.subst₁ w.wk).subst₁ v := by
  show e.subst _ = (e.subst _).subst _
  rw [Val.subst_subst, Subst.id_cons_cons_eq]

/-- Weakening by two variables then substituting for both is the identity. -/
theorem Val.wk₂_subst₂ {Γ : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (Γ) C) (v : Val S Γ A)
    (w : Val S Γ B) : (e.ren (Ren.wk.comp Ren.wk)).subst₂ v w = e :=
  (Val.subst_ren _ _ e).trans (Val.subst_id e)

/-- `substTop` commutes with substitution. -/
theorem Val.substTop_subst {Γ Γ' : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (A :: Γ) C)
    (h : Val S (B :: Γ) A) (σ : Subst Γ Γ') :
    (e.substTop h).subst σ.lift = (e.subst σ.lift).substTop (h.subst σ.lift) := by
  show (e.subst _).subst _ = (e.subst _).subst _
  rw [Val.subst_subst, Val.subst_subst, Subst.wk_cons_comp_lift]

/-- `substTop` commutes with renaming. -/
theorem Val.substTop_ren {Γ Γ' : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (A :: Γ) C)
    (h : Val S (B :: Γ) A) (ρ : Ren Γ Γ') :
    (e.substTop h).ren ρ.lift = (e.ren ρ.lift).substTop (h.ren ρ.lift) := by
  show (e.subst _).ren _ = (e.ren _).subst _
  rw [Val.ren_subst, Val.subst_ren, Subst.wk_cons_thenRen_lift]

/-- `e[h/w][v/x] = e[h[v/x]/w]`. -/
theorem Val.substTop_subst₁ {Γ : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (A :: Γ) C)
    (h : Val S (B :: Γ) A) (v : Val S Γ B) :
    (e.substTop h).subst₁ v = e.subst₁ (h.subst₁ v) := by
  show (e.subst _).subst _ = e.subst _
  rw [Val.subst_subst, Subst.wk_cons_comp_id_cons]

/-- `e[x/w] = e`, for `x` the newest variable. -/
theorem Val.substTop_var {Γ : Ctx S} {A : VTy S.Base} {C : VTy S.Base} (e : Val S (A :: Γ) C) :
    e.substTop (.var .z) = e := by
  show e.subst _ = _
  rw [Subst.wk_cons_var, Val.subst_id]

/-- `substTop` of a weakened term is a weakening. -/
theorem Val.wk_substTop {Γ : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (Γ) C) (h : Val S (B :: Γ) A) :
    e.wk.substTop h = e.wk :=
  (Val.wk_subst_cons e _ h).trans (Val.subst_wk e)

/-- `[(x, y)/w]` commutes with substitution. -/
theorem Val.subst_pair_subst {Γ Γ' : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (.prod A B :: Γ) C)
    (σ : Subst Γ Γ') :
    (e.subst Subst.pair).subst σ.lift.lift = (e.subst σ.lift).subst Subst.pair := by
  rw [Val.subst_subst, Val.subst_subst, Subst.pair_comp_lift_lift]

/-- `[(x, y)/w]` commutes with renaming. -/
theorem Val.subst_pair_ren {Γ Γ' : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (.prod A B :: Γ) C)
    (ρ : Ren Γ Γ') :
    (e.subst Subst.pair).ren ρ.lift.lift = (e.ren ρ.lift).subst Subst.pair := by
  rw [Val.ren_subst, Val.subst_ren, Subst.pair_thenRen_lift_lift]

/-- `e[(x, y)/w][v/x, w'/y] = e[(v, w')/w]`. -/
theorem Val.subst_pair_subst₂ {Γ : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (.prod A B :: Γ) C)
    (v : Val S Γ A) (w : Val S Γ B) :
    (e.subst Subst.pair).subst₂ v w = e.subst₁ (.pair v w) := by
  show (e.subst _).subst _ = e.subst _
  rw [Val.subst_subst, Subst.pair_comp_id_cons_cons]

/-- The β-redex left by `[(x, y)/w]` under a pattern-matching `let`: the bound pair is put back. -/
theorem Val.wk₁₁_subst_pair_subst₂ {Γ : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (B :: A :: Γ) C) :
    ((e.ren Ren.wk.lift.lift).subst (Subst.pair (A := A) (B := B)).lift.lift).subst₂
      (.var (.s .z)) (.var .z) = e :=
  Val.proof_wk₁₁_subst_pair_subst₂ e

/-- `[(x, y)/w]` on a weakened term weakens it by two variables. -/
theorem Val.wk_subst_pair {Γ : Ctx S} {A B : VTy S.Base} {C : VTy S.Base} (e : Val S (Γ) C) :
    e.wk.subst (Subst.pair (A := A) (B := B)) = e.ren (Ren.wk.comp Ren.wk) :=
  (Val.wk_subst_cons e _ _).trans (Val.ren_eq_subst _ e).symm

/-- Substituting under a binder and then for the bound variable. -/
theorem Cmp.subst_lift_subst_cons {Γ Γ' Γ'' : Ctx S} {A : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (A :: Γ) Δ P)
    (σ : Subst Γ Γ') (τ : Subst Γ' Γ'') (v : Val S Γ'' A) :
    (e.subst σ.lift).subst (τ.cons v) = e.subst ((σ.comp τ).cons v) := by
  rw [Cmp.subst_subst, Subst.lift_comp_cons]

/-- Substituting under a binder and then for the bound variable. -/
theorem Cmp.subst_lift_subst₁ {Γ Γ' : Ctx S} {A : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (A :: Γ) Δ P)
    (σ : Subst Γ Γ') (v : Val S Γ' A) : (e.subst σ.lift).subst₁ v = e.subst (σ.cons v) := by
  show (e.subst _).subst _ = _
  rw [Cmp.subst_lift_subst_cons, Subst.comp_id]

/-- Renaming under a binder and then substituting for the bound variable. -/
theorem Cmp.ren_lift_subst₁ {Γ Γ' : Ctx S} {A : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (A :: Γ) Δ P)
    (ρ : Ren Γ Γ') (v : Val S Γ' A) :
    (e.ren ρ.lift).subst₁ v = e.subst ((Subst.ofRen ρ).cons v) := by
  show (e.ren _).subst _ = _
  rw [Cmp.subst_ren, Ren.lift_thenSubst_cons]; rfl

/-- `e[v/x]σ = (eσ)[vσ/x]`. -/
theorem Cmp.subst₁_subst {Γ Γ' : Ctx S} {A : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (A :: Γ) Δ P) (v : Val S Γ A)
    (σ : Subst Γ Γ') : (e.subst₁ v).subst σ = (e.subst σ.lift).subst₁ (v.subst σ) := by
  show (e.subst _).subst _ = (e.subst _).subst _
  rw [Cmp.subst_subst, Cmp.subst_subst, Subst.id_cons_comp]

/-- `e[v/x]ρ = (eρ)[vρ/x]`. -/
theorem Cmp.subst₁_ren {Γ Γ' : Ctx S} {A : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (A :: Γ) Δ P) (v : Val S Γ A)
    (ρ : Ren Γ Γ') : (e.subst₁ v).ren ρ = (e.ren ρ.lift).subst₁ (v.ren ρ) := by
  show (e.subst _).ren _ = (e.ren _).subst _
  rw [Cmp.ren_subst, Cmp.subst_ren, Subst.id_cons_thenRen]

/-- `e[v/x, w/y]σ = (eσ)[vσ/x, wσ/y]`. -/
theorem Cmp.subst₂_subst {Γ Γ' : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (B :: A :: Γ) Δ P)
    (v : Val S Γ A) (w : Val S Γ B) (σ : Subst Γ Γ') :
    (e.subst₂ v w).subst σ = (e.subst σ.lift.lift).subst₂ (v.subst σ) (w.subst σ) := by
  show (e.subst _).subst _ = (e.subst _).subst _
  rw [Cmp.subst_subst, Cmp.subst_subst, Subst.id_cons_cons_comp]

/-- `e[v/x, w/y]ρ = (eρ)[vρ/x, wρ/y]`. -/
theorem Cmp.subst₂_ren {Γ Γ' : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (B :: A :: Γ) Δ P)
    (v : Val S Γ A) (w : Val S Γ B) (ρ : Ren Γ Γ') :
    (e.subst₂ v w).ren ρ = (e.ren ρ.lift.lift).subst₂ (v.ren ρ) (w.ren ρ) := by
  show (e.subst _).ren _ = (e.ren _).subst _
  rw [Cmp.ren_subst, Cmp.subst_ren, Subst.id_cons_cons_thenRen]

/-- `subst₂` is two single substitutions. -/
theorem Cmp.subst₂_eq {Γ : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (B :: A :: Γ) Δ P)
    (v : Val S Γ A) (w : Val S Γ B) : e.subst₂ v w = (e.subst₁ w.wk).subst₁ v := by
  show e.subst _ = (e.subst _).subst _
  rw [Cmp.subst_subst, Subst.id_cons_cons_eq]

/-- Weakening by two variables then substituting for both is the identity. -/
theorem Cmp.wk₂_subst₂ {Γ : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (Γ) Δ P) (v : Val S Γ A)
    (w : Val S Γ B) : (e.ren (Ren.wk.comp Ren.wk)).subst₂ v w = e :=
  (Cmp.subst_ren _ _ e).trans (Cmp.subst_id e)

/-- `substTop` commutes with substitution. -/
theorem Cmp.substTop_subst {Γ Γ' : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (A :: Γ) Δ P)
    (h : Val S (B :: Γ) A) (σ : Subst Γ Γ') :
    (e.substTop h).subst σ.lift = (e.subst σ.lift).substTop (h.subst σ.lift) := by
  show (e.subst _).subst _ = (e.subst _).subst _
  rw [Cmp.subst_subst, Cmp.subst_subst, Subst.wk_cons_comp_lift]

/-- `substTop` commutes with renaming. -/
theorem Cmp.substTop_ren {Γ Γ' : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (A :: Γ) Δ P)
    (h : Val S (B :: Γ) A) (ρ : Ren Γ Γ') :
    (e.substTop h).ren ρ.lift = (e.ren ρ.lift).substTop (h.ren ρ.lift) := by
  show (e.subst _).ren _ = (e.ren _).subst _
  rw [Cmp.ren_subst, Cmp.subst_ren, Subst.wk_cons_thenRen_lift]

/-- `e[h/w][v/x] = e[h[v/x]/w]`. -/
theorem Cmp.substTop_subst₁ {Γ : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (A :: Γ) Δ P)
    (h : Val S (B :: Γ) A) (v : Val S Γ B) :
    (e.substTop h).subst₁ v = e.subst₁ (h.subst₁ v) := by
  show (e.subst _).subst _ = e.subst _
  rw [Cmp.subst_subst, Subst.wk_cons_comp_id_cons]

/-- `e[x/w] = e`, for `x` the newest variable. -/
theorem Cmp.substTop_var {Γ : Ctx S} {A : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (A :: Γ) Δ P) :
    e.substTop (.var .z) = e := by
  show e.subst _ = _
  rw [Subst.wk_cons_var, Cmp.subst_id]

/-- `substTop` of a weakened term is a weakening. -/
theorem Cmp.wk_substTop {Γ : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (Γ) Δ P) (h : Val S (B :: Γ) A) :
    e.wk.substTop h = e.wk :=
  (Cmp.wk_subst_cons e _ h).trans (Cmp.subst_wk e)

/-- `[(x, y)/w]` commutes with substitution. -/
theorem Cmp.subst_pair_subst {Γ Γ' : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (.prod A B :: Γ) Δ P)
    (σ : Subst Γ Γ') :
    (e.subst Subst.pair).subst σ.lift.lift = (e.subst σ.lift).subst Subst.pair := by
  rw [Cmp.subst_subst, Cmp.subst_subst, Subst.pair_comp_lift_lift]

/-- `[(x, y)/w]` commutes with renaming. -/
theorem Cmp.subst_pair_ren {Γ Γ' : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (.prod A B :: Γ) Δ P)
    (ρ : Ren Γ Γ') :
    (e.subst Subst.pair).ren ρ.lift.lift = (e.ren ρ.lift).subst Subst.pair := by
  rw [Cmp.ren_subst, Cmp.subst_ren, Subst.pair_thenRen_lift_lift]

/-- `e[(x, y)/w][v/x, w'/y] = e[(v, w')/w]`. -/
theorem Cmp.subst_pair_subst₂ {Γ : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (.prod A B :: Γ) Δ P)
    (v : Val S Γ A) (w : Val S Γ B) :
    (e.subst Subst.pair).subst₂ v w = e.subst₁ (.pair v w) := by
  show (e.subst _).subst _ = e.subst _
  rw [Cmp.subst_subst, Subst.pair_comp_id_cons_cons]

/-- The β-redex left by `[(x, y)/w]` under a pattern-matching `let`: the bound pair is put back. -/
theorem Cmp.wk₁₁_subst_pair_subst₂ {Γ : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (B :: A :: Γ) Δ P) :
    ((e.ren Ren.wk.lift.lift).subst (Subst.pair (A := A) (B := B)).lift.lift).subst₂
      (.var (.s .z)) (.var .z) = e :=
  Cmp.proof_wk₁₁_subst_pair_subst₂ e

/-- `[(x, y)/w]` on a weakened term weakens it by two variables. -/
theorem Cmp.wk_subst_pair {Γ : Ctx S} {A B : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base} (e : Cmp S (Γ) Δ P) :
    e.wk.subst (Subst.pair (A := A) (B := B)) = e.ren (Ren.wk.comp Ren.wk) :=
  (Cmp.wk_subst_cons e _ _).trans (Cmp.ren_eq_subst _ e).symm

/-! ## Substitution for the stoup -/

/-- `stoup` is a left unit for stoup substitution. -/
@[simp] theorem Cmp.stoup_ssubst {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ P) :
    Cmp.stoup.ssubst t = t :=
  Cmp.proof_stoup_ssubst t

/-- Renaming commutes with substitution for the stoup. -/
theorem Cmp.ssubst_ren : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} (ρ : Ren Γ Γ')
    (u : Cmp S Γ (some P) Q) (t : Cmp S Γ Δ P), (u.ssubst t).ren ρ = (u.ren ρ).ssubst (t.ren ρ) :=
  @Cmp.proof_ssubst_ren S

/-- Substitution of values commutes with substitution for the stoup. -/
theorem Cmp.ssubst_subst : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base} (σ : Subst Γ Γ')
    (u : Cmp S Γ (some P) Q) (t : Cmp S Γ Δ P),
    (u.ssubst t).subst σ = (u.subst σ).ssubst (t.subst σ) :=
  @Cmp.proof_ssubst_subst S

/-- Substitution for the stoup is associative. -/
theorem Cmp.ssubst_ssubst : ∀ {Γ : Ctx S} {Δ : Stoup S} {P Q R : CTy S.Base}
    (u : Cmp S Γ (some Q) R) (t : Cmp S Γ (some P) Q) (s : Cmp S Γ Δ P),
    (u.ssubst t).ssubst s = u.ssubst (t.ssubst s) :=
  @Cmp.proof_ssubst_ssubst S

/-- `stoup` is a right unit for stoup substitution. -/
@[simp] theorem Cmp.ssubst_stoup : ∀ {Γ : Ctx S} {P Q : CTy S.Base} (u : Cmp S Γ (some P) Q),
    u.ssubst .stoup = u :=
  @Cmp.proof_ssubst_stoup S

/-- Weakening commutes with substitution for the stoup. -/
theorem Cmp.ssubst_wk {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P Q : CTy S.Base}
    (u : Cmp S Γ (some P) Q) (t : Cmp S Γ Δ P) :
    (u.ssubst t).wk (B := A) = u.wk.ssubst t.wk := Cmp.ssubst_ren _ u t

/-- `u[t/z][v/x] = u[v/x][t[v/x]/z]`. -/
theorem Cmp.ssubst_subst₁ {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P Q : CTy S.Base}
    (u : Cmp S (A :: Γ) (some P) Q) (t : Cmp S (A :: Γ) Δ P) (v : Val S Γ A) :
    (u.ssubst t).subst₁ v = (u.subst₁ v).ssubst (t.subst₁ v) := Cmp.ssubst_subst _ u t

/-- If `x` is not free in `e` then `e[u/z][v/x] = e[u[v/x]/z]`. -/
theorem Cmp.wk_ssubst_subst₁ {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P Q : CTy S.Base}
    (e : Cmp S Γ (some P) Q) (u : Cmp S (A :: Γ) Δ P) (v : Val S Γ A) :
    (e.wk.ssubst u).subst₁ v = e.ssubst (u.subst₁ v) := by
  rw [Cmp.ssubst_subst₁, Cmp.wk_subst₁]

end EEC

end SSA
