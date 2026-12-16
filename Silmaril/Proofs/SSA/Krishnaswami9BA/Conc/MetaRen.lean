module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRen.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

variable {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

theorem CJudg9BA.proof_subst_ofRen : (j : CJudg9BA T 𝓔) → {Δ : Ctx S} → {ζ : Comp Δ} →
    (ρ : MRen j.mark ζ) → j.subst (MSubst.ofRen ρ) = j.ren ρ
  | .reg μ L r P ε, _, _, ρ => by
    show CJudg9BA.reg μ _ _ _ _ = CJudg9BA.reg μ _ _ _ _
    rw [MSubst.ofRen_all, LTyRD16.substS_ofRen ρ.all L, CTm9BA.subst_ofRen r ρ, AssnD16.substS_ofRen P ρ.all]
    rfl
  | .lab μ L t M, _, _, ρ => by
    show CJudg9BA.lab μ _ _ _ = CJudg9BA.lab μ _ _ _
    rw [MSubst.ofRen_all, LTyRD16.substS_ofRen ρ.all L, CTm9BA.subst_ofRen t ρ, LTyRD16.substS_ofRen ρ.all M]
  | .eqReg b L r r' P, _, _, ρ => by
    show CJudg9BA.eqReg b _ _ _ _ = CJudg9BA.eqReg b _ _ _ _
    rw [MSubst.ofRen_all, LTyRD16.substS_ofRen ρ.all L, CTm9BA.subst_ofRen r ρ, CTm9BA.subst_ofRen r' ρ,
      AssnD16.substS_ofRen P ρ.all]
  | .eqLab b L t t' M, _, _, ρ => by
    show CJudg9BA.eqLab b _ _ _ _ = CJudg9BA.eqLab b _ _ _ _
    rw [MSubst.ofRen_all, LTyRD16.substS_ofRen ρ.all L, CTm9BA.subst_ofRen t ρ, CTm9BA.subst_ofRen t' ρ,
      LTyRD16.substS_ofRen ρ.all M]

theorem CJudg9BA.proof_wk_eq_ren (A : S.Ty) : (j : CJudg9BA T 𝓔) →
    j.wk A = j.ren (ζ := j.mark.c (A := A)) MRen.wkC
  | .reg μ L r P ε => by
    show CJudg9BA.reg μ _ _ _ _ = CJudg9BA.reg μ _ _ _ _
    rw [LTyRD16.wk_eq_ren, AssnD16.wk_eq_ren, 𝓔.wk_eq]
    rfl
  | .lab μ L t M => by
    show CJudg9BA.lab μ _ _ _ = CJudg9BA.lab μ _ _ _
    rw [MRen.wkC_all, LTyRD16.wk_eq_ren, LTyRD16.wk_eq_ren]
  | .eqReg b L r r' P => by
    show CJudg9BA.eqReg b _ _ _ _ = CJudg9BA.eqReg b _ _ _ _
    rw [MRen.wkC_all, LTyRD16.wk_eq_ren, AssnD16.wk_eq_ren]
  | .eqLab b L t t' M => by
    show CJudg9BA.eqLab b _ _ _ _ = CJudg9BA.eqLab b _ _ _ _
    rw [MRen.wkC_all, LTyRD16.wk_eq_ren, LTyRD16.wk_eq_ren]

theorem CJudg9BA.proof_wkG_eq_ren (A : S.Ty) : (j : CJudg9BA T 𝓔) →
    j.wkG A = j.ren (ζ := j.mark.g (A := A)) MRen.wkG
  | .reg μ L r P ε => by
    show CJudg9BA.reg μ _ _ _ _ = CJudg9BA.reg μ _ _ _ _
    rw [LTyRD16.wk_eq_ren, AssnD16.wk_eq_ren, 𝓔.wk_eq]
    rfl
  | .lab μ L t M => by
    show CJudg9BA.lab μ _ _ _ = CJudg9BA.lab μ _ _ _
    rw [LTyRD16.wk_eq_ren, LTyRD16.wk_eq_ren]
    rfl
  | .eqReg b L r r' P => by
    show CJudg9BA.eqReg b _ _ _ _ = CJudg9BA.eqReg b _ _ _ _
    rw [LTyRD16.wk_eq_ren, AssnD16.wk_eq_ren]
    rfl
  | .eqLab b L t t' M => by
    show CJudg9BA.eqLab b _ _ _ _ = CJudg9BA.eqLab b _ _ _ _
    rw [LTyRD16.wk_eq_ren, LTyRD16.wk_eq_ren]
    rfl

end Ref

end SSA
