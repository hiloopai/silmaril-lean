module

public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.TotClSound.Thms

public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.EqPoolHolesRuns.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.SoundRunsOrder.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC.Conc.EqPoolHolesRuns

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/EqPoolHolesRuns.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63` and
`8d3c3398f1c98f48710238068c37b3059f4703a8`.
-/

public section

namespace SSA.V029ee33c.Ref

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
  {P : CAssn T Γ}

section Order

variable {R : Bool → CRule → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.SatOrder (SSA.SC.EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax b)
  (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (SSA.SC.EqSemRuns.pool T hE hI hW1 hL))
  (hU : ∀ b, R b .fixUnif → (SSA.SC.EqSemRuns.pool T hE hI hW1 hL).Unif) (hRT : ¬ R false .roInvTot)

include hSg h𝓔 hnb hLaw hDet hU hRT

theorem CDerOn.ctxEq {b : Bool} (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CDerOn.proof_ctxEq hE hI hW1 hL hSg h𝓔 hnb hLaw hDet hU hRT h

end Order

end SSA.V029ee33c.Ref

namespace SSA.V8d3c3398.Ref

/-! The level-reading statements retain their hypotheses under explicit names. -/

alias CDerOn.ctxEq_lvl := SSA.V029ee33c.Ref.CDerOn.ctxEq

end SSA.V8d3c3398.Ref

namespace SSA.V8d3c3398.Ref

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Nom SepAlg
open scoped Pointwise ProdAlg
open V029ee33c.Ref (CRule CDerOn CEffAlg)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
  {P : CAssn T Γ}

section OrderTotCl

variable {R : Bool → CRule → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hLaw : ∀ b, R b .law → V8360033b.SC.EqSemRuns.SatOrderIn (SSA.SC.EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax (V5f8fd950.Ref.scTotCl T) b)
  (hU : ∀ b, R b .fixUnif → (SSA.SC.EqSemRuns.pool T hE hI hW1 hL).Unif)

include hSg h𝓔 hnb hLaw hU

/-- No run-valid hole context distinguishes the equation by return, divergence or deadlock. -/
theorem CDerOn.ctxEq {b : Bool} (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ := CDerOn.eqReg_pool hE hI hW1 hL hSg h𝓔 hnb hLaw hU h
  exact V4b3f8f5b.SC.PoolEqAtRuns.ctxEqRuns hE hI hW1 hnb hL hv hv' hp

end OrderTotCl

end SSA.V8d3c3398.Ref
