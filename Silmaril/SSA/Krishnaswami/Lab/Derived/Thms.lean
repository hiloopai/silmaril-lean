module

public import Silmaril.SSA.Krishnaswami.Lab.Derived.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Lab.Derived

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Derived.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

/-! ## The value theory -/

namespace VEqv

variable {Γ Δ : Ctx S} {A B : S.Ty}

/-- The value theory is closed under renaming. -/
theorem ren {v v' : Tm S .pure Γ A} (h : VEqv v v') (ρ : Ren Γ Δ) :
    VEqv (v.ren ρ) (v'.ren ρ) :=
  proof_ren h ρ

/-- The value theory is closed under weakening. -/
theorem wk {v v' : Tm S .pure Γ A} (h : VEqv v v') : VEqv (v.wk (B := B)) v'.wk := h.ren _

/-- The value theory is closed under substitution. -/
theorem subst {v v' : Tm S .pure Γ A} (h : VEqv v v') (σ : Subst Γ Δ) :
    VEqv (v.subst σ) (v'.subst σ) :=
  proof_subst h σ

end VEqv

namespace VSubstEqv

variable {Γ Δ : Ctx S} {A : S.Ty}

theorem refl (σ : Subst Γ Δ) : VSubstEqv σ σ := fun _ _ => .refl _

theorem symm {σ σ' : Subst Γ Δ} (h : VSubstEqv σ σ') : VSubstEqv σ' σ := fun _ x => (h x).symm

theorem trans {σ σ' σ'' : Subst Γ Δ} (h : VSubstEqv σ σ') (h' : VSubstEqv σ' σ'') :
    VSubstEqv σ σ'' := fun _ x => (h x).trans (h' x)

/-- Extending provably equal substitutions by provably equal values. -/
theorem cons {σ σ' : Subst Γ Δ} {v v' : Tm S .pure Δ A} (h : VSubstEqv σ σ') (hv : VEqv v v') :
    VSubstEqv (σ.cons v) (σ'.cons v')
  | _, .z => hv
  | _, .s x => h x

/-- Lifting provably equal substitutions under a binder. -/
theorem lift {σ σ' : Subst Γ Δ} (h : VSubstEqv σ σ') :
    VSubstEqv (σ.lift (A := A)) (σ'.lift (A := A)) :=
  proof_lift h

end VSubstEqv

namespace VEqv

variable {Γ Δ : Ctx S} {A B C : S.Ty}

/-- Substituting provably equal values into a value gives provably equal values
(proofs.md 2.2(a) for values, for simultaneous substitutions). -/
theorem subst_congr : {Γ Δ : Ctx S} → {A : S.Ty} → (e : Tm S .pure Γ A) → {σ σ' : Subst Γ Δ} →
    VSubstEqv σ σ' → VEqv (e.subst σ) (e.subst σ') :=
  proof_subst_congr

/-- Provably equal values under provably equal substitutions. -/
theorem subst_vsubstEqv {e e' : Tm S .pure Γ A} {σ σ' : Subst Γ Δ} (he : VEqv e e')
    (h : VSubstEqv σ σ') : VEqv (e.subst σ) (e'.subst σ') :=
  (he.subst σ).trans (subst_congr e' h)

/-- proofs.md 2.2(a) for values: if `v = v'` then `e[v/x] = e[v'/x]`. -/
theorem subst₁_congr (e : Tm S .pure (A :: Γ) B) {v v' : Tm S .pure Γ A} (h : VEqv v v') :
    VEqv (e.subst₁ v) (e.subst₁ v') :=
  subst_congr e ((VSubstEqv.refl _).cons h)

/-- Both arguments of a single substitution at once. -/
theorem subst₁ {e e' : Tm S .pure (A :: Γ) B} {v v' : Tm S .pure Γ A} (he : VEqv e e')
    (h : VEqv v v') : VEqv (e.subst₁ v) (e'.subst₁ v') :=
  subst_vsubstEqv he ((VSubstEqv.refl _).cons h)

/-- Both arguments of a double substitution at once. -/
theorem subst₂ {e e' : Tm S .pure (B :: A :: Γ) C} {v v' : Tm S .pure Γ A}
    {w w' : Tm S .pure Γ B} (he : VEqv e e') (hv : VEqv v v') (hw : VEqv w w') :
    VEqv (e.subst₂ v w) (e'.subst₂ v' w') :=
  subst_vsubstEqv he (((VSubstEqv.refl _).cons hv).cons hw)

/-- Both arguments of `substTop` at once. -/
theorem substTop {A' : S.Ty} {e e' : Tm S .pure (A' :: Γ) B} {h h' : Tm S .pure (A :: Γ) A'}
    (he : VEqv e e') (hh : VEqv h h') : VEqv (e.substTop h) (e'.substTop h') :=
  subst_vsubstEqv he ((VSubstEqv.refl _).cons hh)

end VEqv

/-! ## The theory of label terms and regions -/

namespace LEqv

variable {Γ Δ : Ctx S} {L L₀ M : S.LTy} {P : S.CTy} {A B : S.Ty}

open LTm

/-- The theory is closed under renaming. -/
theorem ren {u u' : LTm S Γ L P} (h : LEqv u u') (ρ : Ren Γ Δ) : LEqv (u.ren ρ) (u'.ren ρ) :=
  proof_ren h ρ

/-- The theory is closed under weakening. -/
theorem wk {u u' : LTm S Γ L P} (h : LEqv u u') : LEqv (u.wk (B := B)) u'.wk := h.ren _

/-- The theory is closed under weakening under a binder. -/
theorem wk₁ {u u' : LTm S (A :: Γ) L P} (h : LEqv u u') : LEqv (u.wk₁ (C := B)) u'.wk₁ :=
  h.ren _

/-- The theory is closed under substitution of values. -/
theorem subst {u u' : LTm S Γ L P} (h : LEqv u u') (σ : Subst Γ Δ) :
    LEqv (u.subst σ) (u'.subst σ) :=
  proof_subst h σ

/-- The theory is closed under stoup substitution, in the term substituted into:
if `u = u'` then `u[θ/k] = u'[θ/k]`. -/
theorem ssubst_left {u u' : LTm S Γ L P} (h : LEqv u u') (θ : Lbl S Γ L₀ L) :
    LEqv (u.ssubst θ) (u'.ssubst θ) :=
  proof_ssubst_left h θ

/-- proofs.md 2.2(a), second statement: if `t = t'` then `u[t/k] = u[t'/k]`. -/
theorem ssubst_right (u : LTm S Γ L P) {t t' : Lbl S Γ L₀ L} (h : LEqv t t') :
    LEqv (u.ssubst t) (u.ssubst t') :=
  (LEqv.slet_beta t u).symm.trans ((LEqv.slet_congr h (.refl u)).trans (LEqv.slet_beta t' u))

/-- The theory is closed under stoup substitution in both arguments. -/
theorem ssubst {u u' : LTm S Γ L P} {t t' : Lbl S Γ L₀ L} (hu : LEqv u u') (ht : LEqv t t') :
    LEqv (u.ssubst t) (u'.ssubst t') :=
  (hu.ssubst_left t).trans (ssubst_right u' ht)

/-- Substituting provably equal values into a label term or region gives provably equal terms
(proofs.md 2.2(a), first statement, for simultaneous substitutions). -/
theorem subst_congr (e : LTm S Γ L P) {σ σ' : Subst Γ Δ} (h : VSubstEqv σ σ') :
    LEqv (e.subst σ) (e.subst σ') :=
  proof_subst_congr e h

/-- Provably equal terms under provably equal substitutions. -/
theorem subst_vsubstEqv {e e' : LTm S Γ L P} {σ σ' : Subst Γ Δ} (he : LEqv e e')
    (h : VSubstEqv σ σ') : LEqv (e.subst σ) (e'.subst σ') :=
  (he.subst σ).trans (subst_congr e' h)

/-- proofs.md 2.2(a), first statement: if `v = v'` then `e[v/x] = e[v'/x]`. -/
theorem subst₁_congr (e : LTm S (A :: Γ) L P) {v v' : Tm S .pure Γ A} (h : VEqv v v') :
    LEqv (e.subst₁ v) (e.subst₁ v') :=
  subst_congr e ((VSubstEqv.refl _).cons h)

/-- Both arguments of a single substitution at once. -/
theorem subst₁ {e e' : LTm S (A :: Γ) L P} {v v' : Tm S .pure Γ A} (he : LEqv e e')
    (h : VEqv v v') : LEqv (e.subst₁ v) (e'.subst₁ v') :=
  subst_vsubstEqv he ((VSubstEqv.refl _).cons h)

/-- Both arguments of a double substitution at once. -/
theorem subst₂ {e e' : LTm S (B :: A :: Γ) L P} {v v' : Tm S .pure Γ A}
    {w w' : Tm S .pure Γ B} (he : LEqv e e') (hv : VEqv v v') (hw : VEqv w w') :
    LEqv (e.subst₂ v w) (e'.subst₂ v' w') :=
  subst_vsubstEqv he (((VSubstEqv.refl _).cons hv).cons hw)

/-- Both arguments of `substTop` at once. -/
theorem substTop {A' : S.Ty} {e e' : LTm S (A' :: Γ) L P} {h h' : Tm S .pure (A :: Γ) A'}
    (he : LEqv e e') (hh : VEqv h h') : LEqv (e.substTop h) (e'.substTop h') :=
  subst_vsubstEqv he ((VSubstEqv.refl _).cons hh)

end LEqv

end SSA
