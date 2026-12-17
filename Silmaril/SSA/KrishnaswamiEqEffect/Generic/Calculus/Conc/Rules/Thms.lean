module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.Rules.Defs

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/Rules.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.

The unrestricted equality interface is from the adjoining `Eq.lean`.
-/

@[expose] public section

namespace SSA.Va743ddf4.Ref

open SSA.Designated SSA.Designated.Ref
open SSA.Specified.Ref (OpSpecs)
open SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}

abbrev CEq (𝒪 : OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (b : Bool) (j : CEqJ T) : Prop :=
  CDer 𝒪 𝓔 Ax (Vff77e904.Ref.CEqJ.judg b j)

variable {𝒪 : OpSpecs T} {Ax : CAx T}

theorem CDer.law' {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (hl : CLaw 𝓔 Ax (CDer 𝒪 𝓔 Ax) b L r r' P) (d : CDer 𝒪 𝓔 Ax (.reg .part L r P ε))
    (d' : CDer 𝒪 𝓔 Ax (.reg .part L r' P ε')) : CDer 𝒪 𝓔 Ax (.eqReg b L r r' P) :=
  .law hl (fun _ h => h) d d'

theorem CDer.thr {j : CJudg T 𝓔} (h : CDer 𝒪 𝓔 Ax j) : CDer 𝒪 𝓔 Ax j.thr := by
  induction h with
  | law hl h₁ h₂ h₃ => exact .law hl.toTrue h₁ h₂ h₃
  | _ => rule_by_tag SSA.Va743ddf4.Ref.CDer <;> assumption

theorem CEq.thr {j : CEqJ T} (h : CEq 𝒪 𝓔 Ax false j) : CEq 𝒪 𝓔 Ax true j := by
  cases j <;> exact CDer.thr h

end SSA.Va743ddf4.Ref
