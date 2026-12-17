module

public import Silmaril.SSA.KrishnaswamiRAErasedRuns.RA.SafetyRunsErase.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyRunsErase.lean
   Revision 63e9a0d7f722db5903860cc7a6fef1b6679a1658. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V63e9a0d7

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : _root_.SSA.RAV.Over I.Mt Mem)

section

variable {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
variable {𝓔 : CEffAlg T}

theorem proof_raRunsSafety_safeIn_iff (j : CJudg T 𝓔) :
    Specified.Ref.CJudg.SafeIn (raRunsSafety R hSg) j ↔ j.SafeRuns := by
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact raRuns_validReg_sc R
    | tot => exact raTot_validReg_sc R
  | lab μ L t M =>
    cases μ with
    | part => exact raRuns_validLab_sc R
    | tot => exact raTot_validLab_sc R
  | eqReg b L r r' P => exact and_congr (raRuns_validReg_sc R) (raRuns_validReg_sc R)
  | eqLab b L t t' M => exact and_congr (raRuns_validLab_sc R) (raRuns_validLab_sc R)

theorem CJudg.proof_semInOrder_raRuns {E : Bool → EqSemRuns T} {j : CJudg T 𝓔} :
    V4b3f8f5b.Ref.CJudg.SemInOrder (raRunsSafety R hSg) E j ↔ V4b3f8f5b.Ref.CJudg.SemOrder E j := by
  cases j with
  | reg μ L r P ε => exact and_congr_left' (proof_raRunsSafety_safeIn_iff R hSg _)
  | lab μ L t M => exact and_congr_left' (proof_raRunsSafety_safeIn_iff R hSg _)
  | eqReg b L r r' P => exact Iff.rfl
  | eqLab b L t t' M => exact Iff.rfl

end

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.proof_sound_ra_order_runs (E : Bool → EqSemRuns T) {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → V4b3f8f5b.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot T) .tot)
    {j : CJudg T 𝓔} (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax Rl j) :
    V4b3f8f5b.Ref.CJudg.SemInOrder (raRunsSafety R hSg) E j :=
  V4b3f8f5b.Ref.CDerOn.soundInOrder (raRunsSafety R hSg) E (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hnb hLaw hLe hDet
    hU hUN
    (fun b hb μ => by
      cases μ with
      | part => exact raRuns_roInvAtR
      | tot => exact raTot_roInvAtR (hRoT b hb))
    (fun j => (proof_raRunsSafety_safeIn_iff R hSg j).1) h

end Ref

end SSA.V63e9a0d7
