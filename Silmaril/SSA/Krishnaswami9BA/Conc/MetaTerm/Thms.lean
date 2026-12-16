module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaTerm.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Subst.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.MetaTerm

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaTerm.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

namespace CTm9BA

/-- A renaming is a substitution. -/
theorem subst_ofRen {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}
    (t : CTm9BA T Γ ξ l P) (ρ : MRen ξ ζ) : t.subst (MSubst.ofRen ρ) = t.ren ρ :=
  proof_subst_ofRen t ρ

/-- Substitutions compose. -/
theorem subst_subst {Γ Δ Θ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {χ : Comp Θ} {l : S.LTy}
    {P : S.CTy} (t : CTm9BA T Γ ξ l P) (σ : MSubst ξ ζ) (τ : MSubst ζ χ) :
    (t.subst σ).subst τ = t.subst (σ.comp τ) :=
  proof_subst_subst t σ τ

/-- Weakening as a substitution. -/
theorem wk_eq_subst {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A : S.Ty}
    (t : CTm9BA T Γ ξ l P) : t.wk (A := A) = t.subst MSubst.wkC9BA := by
  rw [MSubst.wkC_eq_ofRen, subst_ofRen]

/-- `t.wk[σ↑] = t[σ].wk` -/
theorem subst_wk {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy} {A : S.Ty}
    (t : CTm9BA T Γ ξ l P) (σ : MSubst ξ ζ) :
    (t.wk (A := A)).subst σ.liftC = (t.subst σ).wk := by
  rw [wk_eq_subst, wk_eq_subst, subst_subst, subst_subst, MSubst.wkC_comp_liftC]

/-- Weakening by a ghost variable as a substitution. -/
theorem wkG_eq_subst {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A : S.Ty}
    (t : CTm9BA T Γ ξ l P) : t.wkG (A := A) = t.subst MSubst.wkG9BA := by
  rw [MSubst.wkG_eq_ofRen, subst_ofRen, wkG]

/-- `t.wkG[σ↑] = t[σ].wkG`, for the lifting under a ghost variable. -/
theorem subst_wkG {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy} {A : S.Ty}
    (t : CTm9BA T Γ ξ l P) (σ : MSubst ξ ζ) :
    (t.wkG (A := A)).subst σ.liftG = (t.subst σ).wkG := by
  rw [wkG_eq_subst, wkG_eq_subst, subst_subst, subst_subst, MSubst.wkG_comp_liftG]

/-- Substitution for the stoup commutes with a substitution of values. -/
theorem ssubst_subst {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l₀ l : S.LTy} {P : S.CTy}
    (u : CTm9BA T Γ ξ l P) (θ : CTm9BA T Γ ξ l₀ (.lab l)) (σ : MSubst ξ ζ) :
    (u.ssubst θ).subst σ = (u.subst σ).ssubst (θ.subst σ) := by
  induction u generalizing Δ l₀ <;> simp_all [CTm9BA.ssubst, CTm9BA.subst, subst_wk, subst_wkG]

/-- Substitution for the stoup commutes with weakening. -/
theorem ssubst_wk {Γ : Ctx S} {ξ : Comp Γ} {l₀ l : S.LTy} {P : S.CTy} {A : S.Ty}
    (u : CTm9BA T Γ ξ l P) (θ : CTm9BA T Γ ξ l₀ (.lab l)) :
    (u.ssubst θ).wk (A := A) = u.wk.ssubst θ.wk := by
  rw [wk_eq_subst, wk_eq_subst, wk_eq_subst, ssubst_subst]

/-- Substitution for the stoup commutes with weakening by a ghost variable. -/
theorem ssubst_wkG {Γ : Ctx S} {ξ : Comp Γ} {l₀ l : S.LTy} {P : S.CTy} {A : S.Ty}
    (u : CTm9BA T Γ ξ l P) (θ : CTm9BA T Γ ξ l₀ (.lab l)) :
    (u.ssubst θ).wkG (A := A) = u.wkG.ssubst θ.wkG := by
  rw [wkG_eq_subst, wkG_eq_subst, wkG_eq_subst, ssubst_subst]

/-- Substitution commutes with the substitution of a logical term for a ghost variable. -/
theorem subst_gsubst₁ {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}
    {A : S.Ty} (r : CTm9BA T (A :: Γ) ξ.g l P) (e : Tm S .pure Γ A) (σ : MSubst ξ ζ) :
    (r.gsubst₁ e).subst σ = (r.subst σ.liftG).gsubst₁ (e.subst σ.all) := by
  simp only [CTm9BA.gsubst₁, subst_subst, MSubst.consG_comp, MSubst.id_comp,
    MSubst.liftG_comp_consG, MSubst.comp_id]

/-- Substitution commutes with a single substitution. -/
theorem subst_subst₁ {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}
    {A : S.Ty} (r : CTm9BA T (A :: Γ) ξ.c l P) (v : Tm S .pure ξ.ctx A) (σ : MSubst ξ ζ) :
    (r.subst₁ v).subst σ = (r.subst σ.liftC).subst₁ (v.subst σ.val) := by
  simp only [CTm9BA.subst₁, subst_subst, MSubst.consC_comp, MSubst.id_comp,
    MSubst.liftC_comp_consC, MSubst.comp_id]

/-- Substitution commutes with a substitution for two variables. -/
theorem subst_subst₂ {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}
    {A B : S.Ty} (r : CTm9BA T (B :: A :: Γ) ξ.c.c l P) (v : Tm S .pure ξ.ctx A)
    (w : Tm S .pure ξ.ctx B) (σ : MSubst ξ ζ) :
    (r.subst₂ v w).subst σ = (r.subst σ.liftC.liftC).subst₂ (v.subst σ.val) (w.subst σ.val) := by
  simp only [CTm9BA.subst₂, subst_subst, MSubst.consC_comp, MSubst.id_comp,
    MSubst.liftC_comp_consC, MSubst.comp_id]

/-- Substitution commutes with `substTop`. -/
theorem subst_substTop {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}
    {A A' : S.Ty} (r : CTm9BA T (A' :: Γ) ξ.c l P) (h : Tm S .pure (A :: ξ.ctx) A')
    (σ : MSubst ξ ζ) :
    (r.substTop h).subst σ.liftC = (r.subst σ.liftC).substTop (h.subst σ.val.lift) := by
  simp only [CTm9BA.substTop, subst_subst, MSubst.liftC_comp_consC, MSubst.consC_comp,
    MSubst.liftC_val, MSubst.wkC_comp_liftC]

/-- Substitution commutes with the substitution of a pair of variables for a variable. -/
theorem subst_pair {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}
    {A B : S.Ty} (r : CTm9BA T (.prod A B :: Γ) ξ.c l P) (σ : MSubst ξ ζ) :
    (r.subst MSubst.pair).subst σ.liftC.liftC = (r.subst σ.liftC).subst MSubst.pair := by
  rw [subst_subst, subst_subst, MSubst.pair_comp_liftC]

end CTm9BA

end Ref

end SSA
