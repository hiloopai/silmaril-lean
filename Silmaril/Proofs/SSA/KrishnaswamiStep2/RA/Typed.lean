module

public import Silmaril.SSA.KrishnaswamiStep2.RA.Typed.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Typed.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {Mem : Type}
  [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

variable {𝓔 : CEffAlg T}

theorem CJudg.proof_rSafe_iff (j : CJudg T 𝓔) : CJudg.RSafe R j ↔ j.SafeByThread := by
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact rValidReg_iff R
    | tot => exact rValidRegT_iff R
  | lab μ L t M =>
    cases μ with
    | part => exact rValidLab_iff R
    | tot => exact rValidLabT_iff R
  | eqReg b L r r' P => exact and_congr (rValidReg_iff R) (rValidReg_iff R)
  | eqLab b L t t' M => exact and_congr (rValidLab_iff R) (rValidLab_iff R)

end Ref

end SSA.Vff77e904
