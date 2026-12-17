module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Conc.EqPoolHolesRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.SoundRunsOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolHolesRuns.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
  {P : CAssn T Γ}

section Order

variable {R : Bool → CRuleD16 → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hLaw : ∀ b, R b .law → SC.EqSemRuns.SatOrder (EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax b)
  (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (EqSemRuns.pool T hE hI hW1 hL))
  (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
  (hRoT : ∀ b, R b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot T) .tot)

include hSg h𝓔 hnb hLaw hDet hU hRoT

theorem CDerOn.ctxEq {b : Bool} (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ :=
    CDerOn.eqReg_pool hE hI hW1 hL hSg h𝓔 hnb hLaw hDet hU hRoT h
  exact V4b3f8f5b.SC.PoolEqAtRuns.ctxEqRuns hE hI hW1 hnb hL hv hv' hp

end Order

end Ref

end SSA.Vff77e904
