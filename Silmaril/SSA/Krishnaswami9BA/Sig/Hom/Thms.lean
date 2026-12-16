module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Hom.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Sig.Hom

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Hom.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

variable {S S' : Sig}

namespace Ren.Over

variable {h : Sig.Hom S S'} {Γ Δ : Ctx S}

theorem lift {ρ : Ren Γ Δ} {ρ' : Ren (h.ctx Γ) (h.ctx Δ)} (H : Ren.Over h ρ ρ') {A : S.Ty} :
    Ren.Over h (ρ.lift (A := A)) ρ'.lift :=
  proof_lift H

theorem swap {A B : S.Ty} : Ren.Over h (Ren.swap (Γ := Γ) (A := A) (B := B)) Ren.swap :=
  proof_swap

end Ren.Over

/-- **The renaming along a morphism commutes with the renaming of variables.** -/
theorem Tm.map_ren (h : Sig.Hom S S') : {ε : Eff} → {Γ Δ : Ctx S} → {A : S.Ty} → (a : Tm S ε Γ A) →
    {ρ : Ren Γ Δ} → {ρ' : Ren (h.ctx Γ) (h.ctx Δ)} → Ren.Over h ρ ρ' →
    (a.ren ρ).map h = (a.map h).ren ρ' :=
  @Tm.proof_map_ren S S' h

theorem Tm.map_wk (h : Sig.Hom S S') {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (a : Tm S ε Γ A) :
    (a.wk (B := B)).map h = (a.map h).wk :=
  Tm.proof_map_wk h a

/-- The renaming along a morphism commutes with subsumption. -/
theorem Tm.map_up (h : Sig.Hom S S') {ε : Eff} : {Γ : Ctx S} → {A : S.Ty} →
    (v : Tm S .pure Γ A) → (v.up (ε := ε)).map h = (v.map h).up :=
  @Tm.proof_map_up S S' h ε

namespace Subst.Over

variable {h : Sig.Hom S S'} {Γ Δ : Ctx S}

theorem id : Subst.Over h (Subst.id Γ) (Subst.id (h.ctx Γ)) :=
  proof_id

theorem wk {A : S.Ty} : Subst.Over h (Subst.wk (Γ := Γ) (A := A)) Subst.wk :=
  proof_wk

theorem wk₂ {A B : S.Ty} : Subst.Over h (Subst.wk₂ (Γ := Γ) (A := A) (B := B)) Subst.wk₂ :=
  proof_wk₂

theorem cons {σ : Subst Γ Δ} {σ' : Subst (h.ctx Γ) (h.ctx Δ)} (H : Subst.Over h σ σ') {A : S.Ty}
    (v : Tm S .pure Δ A) : Subst.Over h (σ.cons v) (σ'.cons (v.map h)) :=
  proof_cons H v

theorem lift {σ : Subst Γ Δ} {σ' : Subst (h.ctx Γ) (h.ctx Δ)} (H : Subst.Over h σ σ') {A : S.Ty} :
    Subst.Over h (σ.lift (A := A)) σ'.lift :=
  proof_lift H

theorem pair {A B : S.Ty} :
    Subst.Over h (Subst.pair (Γ := Γ) (A := A) (B := B)) Subst.pair :=
  proof_pair

end Subst.Over

/-- **The renaming along a morphism commutes with substitution.** -/
theorem Tm.map_subst (h : Sig.Hom S S') : {ε : Eff} → {Γ Δ : Ctx S} → {A : S.Ty} →
    (a : Tm S ε Γ A) → {σ : Subst Γ Δ} → {σ' : Subst (h.ctx Γ) (h.ctx Δ)} → Subst.Over h σ σ' →
    (a.subst σ).map h = (a.map h).subst σ' :=
  @Tm.proof_map_subst S S' h

theorem Subst.map_over (h : Sig.Hom S S') : {Γ Δ : Ctx S} → (σ : Subst Γ Δ) →
    Subst.Over h σ (σ.map h) :=
  @Subst.proof_map_over S S' h

variable {h : Sig.Hom S S'} {ε : Eff} {Γ : Ctx S} {A B C A' : S.Ty}

theorem Tm.map_subst₁ (b : Tm S ε (A :: Γ) B) (v : Tm S .pure Γ A) :
    (b.subst₁ v).map h = (b.map h).subst₁ (v.map h) :=
  Tm.proof_map_subst₁ b v

theorem Tm.map_subst₂ (e : Tm S ε (B :: A :: Γ) C) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    (e.subst₂ v w).map h = (e.map h).subst₂ (v.map h) (w.map h) :=
  Tm.proof_map_subst₂ e v w

theorem Tm.map_substTop (b : Tm S ε (A' :: Γ) B) (v : Tm S .pure (A :: Γ) A') :
    (b.substTop v).map h = (b.map h).substTop (v.map h) :=
  Tm.proof_map_substTop b v

theorem Tm.map_subst_pair (e : Tm S ε (.prod A B :: Γ) C) :
    (e.subst Subst.pair).map h = (e.map h).subst Subst.pair :=
  Tm.proof_map_subst_pair e

/-! ## Equations between values -/

theorem VEqv.castTy {Γ : Ctx S} {A B : S.Ty} (e : A = B) {v v' : Tm S .pure Γ A}
    (hv : VEqv v v') : VEqv (Tm.castTy e v) (Tm.castTy e v') :=
  VEqv.proof_castTy e hv

/-- **An equation between values goes along a morphism.** -/
theorem VEqv.map (h : Sig.Hom S S') {Γ : Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A}
    (hv : VEqv v v') : VEqv (v.map h) (v'.map h) :=
  VEqv.proof_map h hv

end SSA
