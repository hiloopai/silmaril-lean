module

public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaRen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRen.lean
   Revision 60339516e2b6f1faa0aac140207081adfca4c53e. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V60339516

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T}

theorem CJudg.proof_wkG_eq_ren (A : S.Ty) : (j : CJudg T 𝓔) →
    CJudg.wkG A j = j.ren (ζ := j.mark.g (A := A)) MRen.wkG
  | .reg μ L r P ε => by
    show Vff77e904.Ref.CJudg.reg μ _ _ _ _ = Vff77e904.Ref.CJudg.reg μ _ _ _ _
    rw [LTyR.wk_eq_ren, Assn.wk_eq_ren, 𝓔.wk_eq]
    rfl
  | .lab μ L t M => by
    show Vff77e904.Ref.CJudg.lab μ _ _ _ = Vff77e904.Ref.CJudg.lab μ _ _ _
    rw [LTyR.wk_eq_ren, LTyR.wk_eq_ren]
    rfl
  | .eqReg b L r r' P => by
    show Vff77e904.Ref.CJudg.eqReg b _ _ _ _ = Vff77e904.Ref.CJudg.eqReg b _ _ _ _
    rw [LTyR.wk_eq_ren, Assn.wk_eq_ren]
    rfl
  | .eqLab b L t t' M => by
    show Vff77e904.Ref.CJudg.eqLab b _ _ _ _ = Vff77e904.Ref.CJudg.eqLab b _ _ _ _
    rw [LTyR.wk_eq_ren, LTyR.wk_eq_ren]
    rfl

end Ref
end SSA.V60339516
