module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaRen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRen.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

variable {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

theorem Graded.CJudg.proof_subst_ofRen : (j : Graded.CJudg T 𝓔) → {Δ : Ctx S} → {ζ : Comp Δ} →
    (ρ : MRen j.mark ζ) → j.subst (MSubst.ofRen ρ) = j.ren ρ
  | .reg μ L r P ε, _, _, ρ => by
    show Graded.CJudg.reg μ _ _ _ _ = Graded.CJudg.reg μ _ _ _ _
    rw [MSubst.ofRen_all, LTyRD16.substS_ofRen ρ.all L, CTm9BA.subst_ofRen r ρ, AssnD16.substS_ofRen P ρ.all]
    rfl
  | .lab μ L t M, _, _, ρ => by
    show Graded.CJudg.lab μ _ _ _ = Graded.CJudg.lab μ _ _ _
    rw [MSubst.ofRen_all, LTyRD16.substS_ofRen ρ.all L, CTm9BA.subst_ofRen t ρ, LTyRD16.substS_ofRen ρ.all M]
  | .eqReg b L r r' P, _, _, ρ => by
    show Graded.CJudg.eqReg b _ _ _ _ = Graded.CJudg.eqReg b _ _ _ _
    rw [MSubst.ofRen_all, LTyRD16.substS_ofRen ρ.all L, CTm9BA.subst_ofRen r ρ, CTm9BA.subst_ofRen r' ρ,
      AssnD16.substS_ofRen P ρ.all]
  | .eqLab b L t t' M, _, _, ρ => by
    show Graded.CJudg.eqLab b _ _ _ _ = Graded.CJudg.eqLab b _ _ _ _
    rw [MSubst.ofRen_all, LTyRD16.substS_ofRen ρ.all L, CTm9BA.subst_ofRen t ρ, CTm9BA.subst_ofRen t' ρ,
      LTyRD16.substS_ofRen ρ.all M]

theorem Graded.CJudg.proof_wk_eq_ren (A : S.Ty) : (j : Graded.CJudg T 𝓔) →
    j.wk A = j.ren (ζ := j.mark.c (A := A)) MRen.wkC
  | .reg μ L r P ε => by
    show Graded.CJudg.reg μ _ _ _ _ = Graded.CJudg.reg μ _ _ _ _
    rw [LTyRD16.wk_eq_ren, AssnD16.wk_eq_ren, 𝓔.wk_eq]
    rfl
  | .lab μ L t M => by
    show Graded.CJudg.lab μ _ _ _ = Graded.CJudg.lab μ _ _ _
    rw [MRen.wkC_all, LTyRD16.wk_eq_ren, LTyRD16.wk_eq_ren]
  | .eqReg b L r r' P => by
    show Graded.CJudg.eqReg b _ _ _ _ = Graded.CJudg.eqReg b _ _ _ _
    rw [MRen.wkC_all, LTyRD16.wk_eq_ren, AssnD16.wk_eq_ren]
  | .eqLab b L t t' M => by
    show Graded.CJudg.eqLab b _ _ _ _ = Graded.CJudg.eqLab b _ _ _ _
    rw [MRen.wkC_all, LTyRD16.wk_eq_ren, LTyRD16.wk_eq_ren]

theorem Graded.CJudg.proof_wkG_eq_ren (A : S.Ty) : (j : Graded.CJudg T 𝓔) →
    j.wkG A = j.ren (ζ := j.mark.g (A := A)) MRen.wkG
  | .reg μ L r P ε => by
    show Graded.CJudg.reg μ _ _ _ _ = Graded.CJudg.reg μ _ _ _ _
    rw [LTyRD16.wk_eq_ren, AssnD16.wk_eq_ren, 𝓔.wk_eq]
    rfl
  | .lab μ L t M => by
    show Graded.CJudg.lab μ _ _ _ = Graded.CJudg.lab μ _ _ _
    rw [LTyRD16.wk_eq_ren, LTyRD16.wk_eq_ren]
    rfl
  | .eqReg b L r r' P => by
    show Graded.CJudg.eqReg b _ _ _ _ = Graded.CJudg.eqReg b _ _ _ _
    rw [LTyRD16.wk_eq_ren, AssnD16.wk_eq_ren]
    rfl
  | .eqLab b L t t' M => by
    show Graded.CJudg.eqLab b _ _ _ _ = Graded.CJudg.eqLab b _ _ _ _
    rw [LTyRD16.wk_eq_ren, LTyRD16.wk_eq_ren]
    rfl

end Ref

end SSA
