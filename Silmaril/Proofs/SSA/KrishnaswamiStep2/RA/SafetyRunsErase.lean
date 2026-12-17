module

public import Silmaril.SSA.KrishnaswamiRAErasedRuns.RA.SafetyRunsErase.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyInst.Part1.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.DetConv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyRunsErase.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)

variable {R} {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
  {A : Set (LPart 𝔸 W T.Fml)}

section

variable (R) {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

variable {𝓔 : CEffAlg T} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

theorem proof_raRunsSafety_safeIn_iff (j : CJudg T 𝓔) : j.SafeIn (V63e9a0d7.Ref.raRunsSafety R hSg) ↔ j.Safe := by
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact V63e9a0d7.Ref.raRuns_validReg_sc R
    | tot => exact raTot_validReg_sc R
  | lab μ L t M =>
    cases μ with
    | part => exact V63e9a0d7.Ref.raRuns_validLab_sc R
    | tot => exact raTot_validLab_sc R
  | eqReg b L r r' P => exact and_congr (V63e9a0d7.Ref.raRuns_validReg_sc R) (V63e9a0d7.Ref.raRuns_validReg_sc R)
  | eqLab b L t t' M => exact and_congr (V63e9a0d7.Ref.raRuns_validLab_sc R) (V63e9a0d7.Ref.raRuns_validLab_sc R)

theorem proof_raRunsSafety_toRuns : Safety.Moded.ToRuns (V63e9a0d7.Ref.raRunsSafety R hSg) 𝓔 :=
  fun j => (proof_raRunsSafety_safeIn_iff R hSg j).1

theorem CJudg.proof_semIn_raRuns {E : Bool → EqSemRuns T} {j : CJudg T 𝓔} :
    j.SemIn (V63e9a0d7.Ref.raRunsSafety R hSg) E ↔ j.Sem E := by
  cases j with
  | reg μ L r P ε => exact and_congr_left' (proof_raRunsSafety_safeIn_iff R hSg _)
  | lab μ L t M => exact and_congr_left' (proof_raRunsSafety_safeIn_iff R hSg _)
  | eqReg b L r r' P => exact Iff.rfl
  | eqLab b L t t' M => exact Iff.rfl

end

variable (R) {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.proof_sound_ra (E : Bool → EqSemRuns T) {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot T) .tot)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemIn (V63e9a0d7.Ref.raRunsSafety R hSg) E :=
  CDerOn.soundIn (V63e9a0d7.Ref.raRunsSafety R hSg) E (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hnb hLaw hLe hDet
    hU hUN
    (fun b hb μ => by
      cases μ with
      | part => exact V63e9a0d7.Ref.raRuns_roInvAtR
      | tot => exact V63e9a0d7.Ref.raTot_roInvAtR (hRoT b hb))
    (proof_raRunsSafety_toRuns R hSg) h

end Ref

end SSA.Vff77e904
