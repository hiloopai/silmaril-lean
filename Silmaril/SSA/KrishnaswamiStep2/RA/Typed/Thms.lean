module

public import Silmaril.SSA.KrishnaswamiStep2.RA.Typed.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStep2.RA.Typed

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

/-- The safety clause of a judgement holds in the RA model exactly if it holds in the SC model. -/
theorem CJudg.rSafe_iff (j : CJudg T 𝓔) : CJudg.RSafe R j ↔ j.SafeByThread :=
  CJudg.proof_rSafe_iff R j

/-- A judgement that has its meaning in the SC model is valid in the RA model. -/
theorem CJudg.SemSeg.rSafe {E : Bool → EqSem T} {Es : EffSem I} {j : CJudg T 𝓔}
    (h : j.SemSeg E Es) : CJudg.RSafe R j :=
  (CJudg.rSafe_iff R j).2 h.valid.1

end Ref

end SSA.Vff77e904
