module

public import Silmaril.SSA.Krishnaswami.EEC.Dual.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Derived.Thms
import Silmaril.Proofs.SSA.Krishnaswami.EEC.DualSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/DualSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# EEC†: the self-translation and substitution (proofs.md §7.4)

* 7.4(a): the translation commutes with renaming and with substitution of values.  These are
  identities of terms: `Val.dv_ren`, `Cmp.dc_ren`, `Val.dv_subst`, `Cmp.dc_subst`, stated for
  simultaneous renamings and substitutions translated by `Ren.dv` and `Subst.dv`.  The forms
  that occur in the rules of the theory follow: weakening (`Val.dv_wk`, `Cmp.dc_wk`, …),
  `subst₁`, `subst₂`, `substTop` and `Subst.pair`.  `Subst.dv_lift`, which `SSA/EEC/Dual.lean`
  left out because it needs `Val.dv_ren`, is proved here, with `Subst.dv_comp` and the other
  composites.
* 7.4(b): the translation turns substitution for the stoup into substitution in the opposite
  order, `(u[t/z])ᶜ = tᶜ[uᶜ/k]`.  This is an equation of EEC†, not an identity of terms:
  `CEq.dc_ssubst`.  It holds for every side condition `U`, since its proof uses only the stoup
  let rule and the commuting conversions of 7.2(b).

The stoup variable of the syntax has no name, so the renamings `[k'/k]` of proofs.md are the
identity, and `tᶜ[N/k]` is `t.dc.ssubst N`.
-/

@[expose] public section


namespace SSA

namespace EEC

variable {S : Sig}

/-! ## 7.4(a): renaming -/

/-- 7.4(a): the translation of values commutes with renaming. -/
theorem Val.dv_ren : ∀ {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') (v : Val S Γ A),
    (v.ren ρ).dv = v.dv.ren ρ.dv :=
  @Val.proof_dv_ren S
/-- 7.4(a): the translation of computations commutes with renaming. -/
theorem Cmp.dc_ren : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (ρ : Ren Γ Γ')
    (t : Cmp S Γ Δ P), (t.ren ρ).dc = t.dc.ren ρ.dv :=
  @Cmp.proof_dc_ren S

/-- The translation commutes with weakening. -/
theorem Val.dv_wk {Γ : Ctx S} {A B : VTy S.Base} (v : Val S Γ A) :
    (v.wk (B := B)).dv = v.dv.wk := by
  rw [Val.dv_ren, Ren.dv_wk]

/-- The translation commutes with weakening. -/
theorem Cmp.dc_wk {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {B : VTy S.Base}
    (t : Cmp S Γ Δ P) : (t.wk (B := B)).dc = t.dc.wk :=
  Cmp.proof_dc_wk t

/-- The translation commutes with weakening under one binder. -/
theorem Val.dv_wk₁ {Γ : Ctx S} {A B C : VTy S.Base} (v : Val S (B :: Γ) A) :
    (v.wk₁ (C := C)).dv = v.dv.wk₁ := by
  rw [Val.dv_ren, Ren.dv_lift, Ren.dv_wk]

/-- The translation commutes with weakening under one binder. -/
theorem Cmp.dc_wk₁ {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {B C : VTy S.Base}
    (t : Cmp S (B :: Γ) Δ P) : (t.wk₁ (C := C)).dc = t.dc.wk₁ := by
  rw [Cmp.dc_ren, Ren.dv_lift, Ren.dv_wk]

/-- The translation commutes with weakening by two variables. -/
theorem Val.dv_wk₂ {Γ : Ctx S} {A B C : VTy S.Base} (v : Val S Γ A) :
    (v.ren ((Ren.wk (A := B)).comp (Ren.wk (A := C)))).dv = v.dv.ren (Ren.wk.comp Ren.wk) := by
  rw [Val.dv_ren, Ren.dv_comp, Ren.dv_wk, Ren.dv_wk]

/-- The translation commutes with weakening by two variables. -/
theorem Cmp.dc_wk₂ {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {B C : VTy S.Base}
    (t : Cmp S Γ Δ P) :
    (t.ren ((Ren.wk (A := B)).comp (Ren.wk (A := C)))).dc = t.dc.ren (Ren.wk.comp Ren.wk) :=
  Cmp.proof_dc_wk₂ t

/-! ## 7.4(a): substitution of values -/

/-- The translation of a lifted substitution.  This needs `Val.dv_wk`. -/
@[simp] theorem Subst.dv_lift {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') :
    (σ.lift (A := A)).dv = σ.dv.lift :=
  Subst.proof_dv_lift σ

/-- 7.4(a): the translation of values commutes with substitution of values. -/
theorem Val.dv_subst : ∀ {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') (v : Val S Γ A),
    (v.subst σ).dv = v.dv.subst σ.dv :=
  @Val.proof_dv_subst S
/-- 7.4(a): the translation of computations commutes with substitution of values. -/
theorem Cmp.dc_subst : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (σ : Subst Γ Γ')
    (t : Cmp S Γ Δ P), (t.subst σ).dc = t.dc.subst σ.dv :=
  @Cmp.proof_dc_subst S

/-! ### Composites -/

@[simp] theorem Subst.dv_ofRen {Γ Γ' : Ctx S} (ρ : Ren Γ Γ') :
    (Subst.ofRen ρ).dv = Subst.ofRen ρ.dv :=
  Subst.proof_dv_ofRen ρ

@[simp] theorem Subst.dv_comp {Γ Γ' Γ'' : Ctx S} (σ : Subst Γ Γ') (τ : Subst Γ' Γ'') :
    (σ.comp τ).dv = σ.dv.comp τ.dv :=
  Subst.proof_dv_comp σ τ

@[simp] theorem Ren.dv_thenSubst {Γ Γ' Γ'' : Ctx S} (ρ : Ren Γ Γ') (σ : Subst Γ' Γ'') :
    (ρ.thenSubst σ).dv = ρ.dv.thenSubst σ.dv :=
  Ren.proof_dv_thenSubst ρ σ

@[simp] theorem Subst.dv_thenRen {Γ Γ' Γ'' : Ctx S} (σ : Subst Γ Γ') (ρ : Ren Γ' Γ'') :
    (σ.thenRen ρ).dv = σ.dv.thenRen ρ.dv :=
  Subst.proof_dv_thenRen σ ρ

/-! ### The single-variable substitutions of the rules -/

/-- 7.4(a): `(w[v/x])ᵛ ≡ wᵛ[vᵛ/x]`. -/
theorem Val.dv_subst₁ {Γ : Ctx S} {A C : VTy S.Base} (w : Val S (A :: Γ) C) (v : Val S Γ A) :
    (w.subst₁ v).dv = w.dv.subst₁ v.dv := by
  rw [Val.dv_subst, Subst.dv_cons, Subst.dv_id]

/-- 7.4(a): `(t[v/x])ᶜ ≡ tᶜ[vᵛ/x]`. -/
theorem Cmp.dc_subst₁ {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base}
    (t : Cmp S (A :: Γ) Δ P) (v : Val S Γ A) : (t.subst₁ v).dc = t.dc.subst₁ v.dv := by
  rw [Cmp.dc_subst, Subst.dv_cons, Subst.dv_id]

/-- `(e[v/x, w/y])ᵛ ≡ eᵛ[vᵛ/x, wᵛ/y]`. -/
theorem Val.dv_subst₂ {Γ : Ctx S} {A B C : VTy S.Base} (e : Val S (B :: A :: Γ) C)
    (v : Val S Γ A) (w : Val S Γ B) : (e.subst₂ v w).dv = e.dv.subst₂ v.dv w.dv := by
  rw [Val.dv_subst, Subst.dv_cons, Subst.dv_cons, Subst.dv_id]

/-- `(e[v/x, w/y])ᶜ ≡ eᶜ[vᵛ/x, wᵛ/y]`. -/
theorem Cmp.dc_subst₂ {Γ : Ctx S} {Δ : Stoup S} {A B : VTy S.Base} {P : CTy S.Base}
    (e : Cmp S (B :: A :: Γ) Δ P) (v : Val S Γ A) (w : Val S Γ B) :
    (e.subst₂ v w).dc = e.dc.subst₂ v.dv w.dv := by
  rw [Cmp.dc_subst, Subst.dv_cons, Subst.dv_cons, Subst.dv_id]

/-- `(e[h/w])ᵛ ≡ eᵛ[hᵛ/w]`, for `h` over a context extended by one variable. -/
theorem Val.dv_substTop {Γ : Ctx S} {A B C : VTy S.Base} (e : Val S (A :: Γ) C)
    (h : Val S (B :: Γ) A) : (e.substTop h).dv = e.dv.substTop h.dv := by
  rw [Val.dv_subst, Subst.dv_cons, Subst.dv_wk]

/-- `(e[h/w])ᶜ ≡ eᶜ[hᵛ/w]`, for `h` over a context extended by one variable. -/
theorem Cmp.dc_substTop {Γ : Ctx S} {Δ : Stoup S} {A B : VTy S.Base} {P : CTy S.Base}
    (e : Cmp S (A :: Γ) Δ P) (h : Val S (B :: Γ) A) :
    (e.substTop h).dc = e.dc.substTop h.dv := by
  rw [Cmp.dc_subst, Subst.dv_cons, Subst.dv_wk]

/-- `(e[(x, y)/w])ᵛ ≡ eᵛ[(x, y)/w]`. -/
theorem Val.dv_subst_pair {Γ : Ctx S} {A B C : VTy S.Base} (e : Val S (.prod A B :: Γ) C) :
    (e.subst Subst.pair).dv = e.dv.subst Subst.pair := by
  rw [Val.dv_subst, Subst.dv_pair]

/-- `(e[(x, y)/w])ᶜ ≡ eᶜ[(x, y)/w]`. -/
theorem Cmp.dc_subst_pair {Γ : Ctx S} {Δ : Stoup S} {A B : VTy S.Base} {P : CTy S.Base}
    (e : Cmp S (.prod A B :: Γ) Δ P) : (e.subst Subst.pair).dc = e.dc.subst Subst.pair := by
  rw [Cmp.dc_subst, Subst.dv_pair]

/-! ## 7.4(b): substitution for the stoup -/

/-- 7.4(b): `(u[t/z])ᶜ = tᶜ[uᶜ/k]`, an equation of EEC†.  Substitution for the stoup becomes
substitution in the opposite order.

The proof is by induction on `u`, with the three kinds of clause of proofs.md: head position
(the clause is `u₁ᶜ[N/k]`, and stoup substitution is associative), the stoup let (by its
β-rule), and the introductions and value eliminations (by the commuting conversions of
7.2(b)). -/
theorem CEq.dc_ssubst (U : Side S) : ∀ {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base}
    (u : Cmp S Γ (some P) Q) (t : Cmp S Γ Δ P), CEq U (u.ssubst t).dc (t.dc.ssubst u.dc) :=
  @CEq.proof_dc_ssubst S U

end EEC

end SSA
