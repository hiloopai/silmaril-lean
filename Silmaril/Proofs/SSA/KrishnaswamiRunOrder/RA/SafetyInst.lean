module

public import Silmaril.SSA.KrishnaswamiStageOps.RA.SafetyInst.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInst.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

variable {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)

variable {R} {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
  {A : Set (LPart 𝔸 W T.Fml)}

variable (R) {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.proof_sound_ra (E : Bool → EqSem T) {Es : EffSem I} {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hLaw : ∀ b, Rl b .law → (E b).SatRun Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : CJudg.RSafe R j := by
  have hin := CDerOn.soundIn (Specified.Ref.raSafety R hSg) E (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg hG hLaw hK hDet hU hUN
    (fun _ _ μ => by
      cases μ with
      | part => exact SafeRel.RoInv.toAt raPart_roInv _
      | tot => exact SafeRel.RoInv.toAt raTot_roInv _)
    (fun _ => Specified.Ref.raSafety_toSC R hSg) h
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact raPart_validReg.1 hin.1
    | tot => exact (rValidRegT_iff R).2 ((raTot_validReg_sc R).1 hin.1)
  | lab μ L t M =>
    cases μ with
    | part => exact raPart_validLab.1 hin.1
    | tot => exact (rValidLabT_iff R).2 ((raTot_validLab_sc R).1 hin.1)
  | eqReg b L r r' P =>
    have heq := hin (Specified.Ref.raSafety_toSC R hSg)
    exact ⟨(rValidReg_iff R).2 (CEqReg.left (E := E b) heq),
      (rValidReg_iff R).2 (CEqReg.right (E := E b) heq)⟩
  | eqLab b L t t' M =>
    have heq := hin (Specified.Ref.raSafety_toSC R hSg)
    exact ⟨(rValidLab_iff R).2 (CEqLab.left (E := E b) heq),
      (rValidLab_iff R).2 (CEqLab.right (E := E b) heq)⟩

end Ref

end SSA.RunOrder
