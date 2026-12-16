module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Typed.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Typed.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

/-! ## Judgements -/

variable {𝓔 : CEffAlg9BA T}

/-- The safety clause of a judgement in the RA model: `CJudg.Safe` with RA validity. -/
def CJudg9BA.RSafe : CJudg9BA T 𝓔 → Prop
  | .reg .part L r P _ => RValidReg R L (fun γ => r.den γ) (fun γ => P.sat γ)
  | .reg .tot L r P _ => RValidRegT R L (fun γ => r.den γ) (fun γ => P.sat γ)
  | .lab .part L t M => RValidLab R L (fun γ e => t.den γ e) (fun γ e => M.at γ e)
  | .lab .tot L t M => RValidLabT R L (fun γ e => t.den γ e) (fun γ e => M.at γ e)
  | .eqReg _ L r r' P => RValidReg R L (fun γ => r.den γ) (fun γ => P.sat γ) ∧
      RValidReg R L (fun γ => r'.den γ) (fun γ => P.sat γ)
  | .eqLab _ L t t' M => RValidLab R L (fun γ e => t.den γ e) (fun γ e => M.at γ e) ∧
      RValidLab R L (fun γ e => t'.den γ e) (fun γ e => M.at γ e)

end Ref

end SSA
