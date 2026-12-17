module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolRGoals.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.EqPoolRGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRGoals.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- **The laws on runs, from the goals.**  For each instance of a law whose two sides are valid,
the pools of the two sides are equal on runs, if the goals for the laws of threads and locks hold
and the laws that are not laws of threads hold on runs. -/
theorem poolEqAt_ofLaws {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T}
    (hThr : PoolThreadLaws T Es 𝓔)
    (hIn : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, CLaw 𝓔 Ax (fun j => j.ValidSeg Es) false L s s' P → CValidReg L s P →
      CValidReg L s' P → Designated.SC.PoolEqAtR s s' P)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P₁ : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.ValidSeg Es) true L s s' P₁)
    (hv : CValidReg L s P₁) (hv' : CValidReg L s' P₁) : Designated.SC.PoolEqAtR s s' P₁ :=
  proof_poolEqAt_ofLaws hThr hIn hl hv hv'

end Ref

end SSA.Vff77e904
