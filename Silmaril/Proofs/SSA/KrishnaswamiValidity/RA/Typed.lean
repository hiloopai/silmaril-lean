module

public import Silmaril.SSA.KrishnaswamiValidity.RA.Typed.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Typed.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

variable {𝓔 : Graded.CEffAlg T}

theorem Graded.CJudg.proof_rSafe_iff (j : Graded.CJudg T 𝓔) : Graded.CJudg.RSafe R j ↔ j.Safe := by
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact rValidReg_iff9BA R
    | tot => exact rValidRegT_iff9BA R
  | lab μ L t M =>
    cases μ with
    | part => exact rValidLab_iff9BA R
    | tot => exact rValidLabT_iff9BA R
  | eqReg b L r r' P => exact and_congr (rValidReg_iff9BA R) (rValidReg_iff9BA R)
  | eqLab b L t t' M => exact and_congr (rValidLab_iff9BA R) (rValidLab_iff9BA R)

end Ref

end SSA
