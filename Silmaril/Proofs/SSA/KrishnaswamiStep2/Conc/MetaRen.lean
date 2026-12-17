module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaRen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRen.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

theorem CJudg.proof_subst_ofRen : (j : CJudg T 𝓔) → {Δ : Ctx S} → {ζ : Comp Δ} →
    (ρ : MRen j.mark ζ) → j.subst (MSubst.ofRen ρ) = j.ren ρ
  | .reg μ L r P ε, _, _, ρ => by
    show CJudg.reg μ _ _ _ _ = CJudg.reg μ _ _ _ _
    erw [LTyR.substS_ofRen ρ.all L, CTm.subst_ofRen r ρ, Assn.substS_ofRen P ρ.all]
    rfl
  | .lab μ L t M, _, _, ρ => by
    show CJudg.lab μ _ _ _ = CJudg.lab μ _ _ _
    erw [LTyR.substS_ofRen ρ.all L, CTm.subst_ofRen t ρ, LTyR.substS_ofRen ρ.all M]
  | .eqReg b L r r' P, _, _, ρ => by
    show CJudg.eqReg b _ _ _ _ = CJudg.eqReg b _ _ _ _
    erw [LTyR.substS_ofRen ρ.all L, CTm.subst_ofRen r ρ, CTm.subst_ofRen r' ρ,
      Assn.substS_ofRen P ρ.all]
  | .eqLab b L t t' M, _, _, ρ => by
    show CJudg.eqLab b _ _ _ _ = CJudg.eqLab b _ _ _ _
    erw [LTyR.substS_ofRen ρ.all L, CTm.subst_ofRen t ρ, CTm.subst_ofRen t' ρ,
      LTyR.substS_ofRen ρ.all M]

theorem CJudg.proof_wk_eq_ren (A : S.Ty) : (j : CJudg T 𝓔) →
    j.wk A = j.ren (ζ := j.mark.c (A := A)) MRen.wkC
  | .reg μ L r P ε => by
    show CJudg.reg μ _ _ _ _ = CJudg.reg μ _ _ _ _
    rw [LTyR.wk_eq_ren, Assn.wk_eq_ren, 𝓔.wk_eq]
    rfl
  | .lab μ L t M => by
    show CJudg.lab μ _ _ _ = CJudg.lab μ _ _ _
    rw [LTyR.wk_eq_ren, LTyR.wk_eq_ren]
    rfl
  | .eqReg b L r r' P => by
    show CJudg.eqReg b _ _ _ _ = CJudg.eqReg b _ _ _ _
    rw [LTyR.wk_eq_ren, Assn.wk_eq_ren]
    rfl
  | .eqLab b L t t' M => by
    show CJudg.eqLab b _ _ _ _ = CJudg.eqLab b _ _ _ _
    rw [LTyR.wk_eq_ren, LTyR.wk_eq_ren]
    rfl

end Ref

end SSA.Vff77e904
