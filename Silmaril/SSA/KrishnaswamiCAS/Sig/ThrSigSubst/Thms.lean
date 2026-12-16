module

public import Silmaril.SSA.KrishnaswamiCAS.Sig.ThrSigSubst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiCAS.Sig.ThrSigSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/ThrSigSubst.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

@[expose] public section

namespace SSA

variable {S : Sig} {E : Type} {src trg : E → SSA.Ty S.Base}

local notation "S'" => Sig.ext S E src trg

namespace Ren.OverL

variable {Γ Δ : Ctx S}

theorem lift {ρ : Ren Γ Δ} {ρ' : Ren (S := S') Γ Δ} (H : Ren.OverL ρ ρ') {A : S.Ty} :
    Ren.OverL (ρ.lift (A := A)) (Ren.lift (S := S') (A := A) ρ') :=
  proof_lift H

end Ren.OverL

/-- **Lifting commutes with renaming.** -/
theorem Tm.lift_ren : {ε : Eff} → {Γ Δ : Ctx S} → {A : S.Ty} → (a : Tm S ε Γ A) →
    {ρ : Ren Γ Δ} → {ρ' : Ren (S := S') Γ Δ} → Ren.OverL ρ ρ' →
    (a.ren ρ).lift (E := E) (src := src) (trg := trg) = a.lift.ren ρ' :=
  @Tm.proof_lift_ren S E src trg

theorem Tm.lift_wk {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (a : Tm S ε Γ A) :
    (a.wk (B := B)).lift (E := E) (src := src) (trg := trg) = Tm.wk (S := S') (B := B) a.lift :=
  Tm.proof_lift_wk a

/-- Lifting commutes with subsumption. -/
theorem Tm.lift_up {ε : Eff} : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (v.up (ε := ε)).lift (E := E) (src := src) (trg := trg) = v.lift.up :=
  @Tm.proof_lift_up S E src trg ε

namespace Subst.OverL

variable {Γ Δ : Ctx S}

theorem liftS (σ : Subst Γ Δ) : Subst.OverL (E := E) (src := src) (trg := trg) σ σ.liftS :=
  fun _ x => by show (σ x.lift.unlift).lift = _; rw [Var.unlift_lift]

theorem id : Subst.OverL (E := E) (src := src) (trg := trg) (Subst.id Γ) (Subst.id (S := S') Γ) :=
  proof_id

theorem wk {A : S.Ty} : Subst.OverL (E := E) (src := src) (trg := trg)
    (Subst.wk (Γ := Γ) (A := A)) (Subst.wk (S := S')) :=
  proof_wk

theorem wk₂ {A B : S.Ty} : Subst.OverL (E := E) (src := src) (trg := trg)
    (Subst.wk₂ (Γ := Γ) (A := A) (B := B)) (Subst.wk₂ (S := S')) :=
  proof_wk₂

theorem cons {σ : Subst Γ Δ} {σ' : Subst (S := S') Γ Δ} (H : Subst.OverL σ σ') {A : S.Ty}
    (v : Tm S .pure Δ A) : Subst.OverL (σ.cons v) (Subst.cons (S := S') σ' v.lift) :=
  proof_cons H v

theorem lift {σ : Subst Γ Δ} {σ' : Subst (S := S') Γ Δ} (H : Subst.OverL σ σ') {A : S.Ty} :
    Subst.OverL (σ.lift (A := A)) (Subst.lift (S := S') (A := A) σ') :=
  proof_lift H

theorem pair {A B : S.Ty} : Subst.OverL (E := E) (src := src) (trg := trg)
    (Subst.pair (Γ := Γ) (A := A) (B := B)) (Subst.pair (S := S')) :=
  proof_pair

end Subst.OverL

/-- **Lifting commutes with substitution.** -/
theorem Tm.lift_subst : {ε : Eff} → {Γ Δ : Ctx S} → {A : S.Ty} → (a : Tm S ε Γ A) →
    {σ : Subst Γ Δ} → {σ' : Subst (S := S') Γ Δ} → Subst.OverL σ σ' →
    (a.subst σ).lift (E := E) (src := src) (trg := trg) = a.lift.subst σ' :=
  @Tm.proof_lift_subst S E src trg

variable {ε : Eff} {Γ : Ctx S} {A B C A' : S.Ty}

theorem Tm.lift_subst₁ (b : Tm S ε (A :: Γ) B) (v : Tm S .pure Γ A) :
    (b.subst₁ v).lift (E := E) (src := src) (trg := trg) = Tm.subst₁ (S := S') b.lift v.lift :=
  Tm.proof_lift_subst₁ b v

theorem Tm.lift_subst₂ (e : Tm S ε (B :: A :: Γ) C) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    (e.subst₂ v w).lift (E := E) (src := src) (trg := trg) =
      Tm.subst₂ (S := S') e.lift v.lift w.lift :=
  Tm.proof_lift_subst₂ e v w

theorem Tm.lift_substTop (b : Tm S ε (A' :: Γ) B) (v : Tm S .pure (A :: Γ) A') :
    (b.substTop v).lift (E := E) (src := src) (trg := trg) =
      Tm.substTop (S := S') b.lift v.lift :=
  Tm.proof_lift_substTop b v

theorem Tm.lift_subst_pair (e : Tm S ε (.prod A B :: Γ) C) :
    (e.subst Subst.pair).lift (E := E) (src := src) (trg := trg) =
      Tm.subst (S := S') Subst.pair e.lift :=
  Tm.proof_lift_subst_pair e

/-! ## Equations between values -/

/-- **An equation between values over `S` is one over the signature with more actions.** -/
theorem VEqv.lift {Γ : Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A} (hv : VEqv v v') :
    VEqv (v.lift (E := E) (src := src) (trg := trg)) v'.lift :=
  VEqv.proof_lift hv

end SSA
