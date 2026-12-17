module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.Typed.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Typed.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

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

/-- The safety clause of a judgement in the RA model: `CJudg.SafeByThread` with RA validity. -/
def CJudg.RSafe : CJudg T 𝓔 → Prop
  | .reg .part L r P _ => RValidReg R L (fun γ => r.den γ) (fun γ => P.sat γ)
  | .reg .tot L r P _ => RValidRegT R L (fun γ => r.den γ) (fun γ => P.sat γ)
  | .lab .part L t M => RValidLab R L (fun γ e => t.den γ e) (fun γ e => M.at γ e)
  | .lab .tot L t M => RValidLabT R L (fun γ e => t.den γ e) (fun γ e => M.at γ e)
  | .eqReg _ L r r' P => RValidReg R L (fun γ => r.den γ) (fun γ => P.sat γ) ∧
      RValidReg R L (fun γ => r'.den γ) (fun γ => P.sat γ)
  | .eqLab _ L t t' M => RValidLab R L (fun γ e => t.den γ e) (fun γ e => M.at γ e) ∧
      RValidLab R L (fun γ e => t'.den γ e) (fun γ e => M.at γ e)

end Ref

end SSA.Vff77e904
