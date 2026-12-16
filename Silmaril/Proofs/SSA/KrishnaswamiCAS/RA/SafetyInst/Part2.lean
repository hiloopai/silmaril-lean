module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyInst.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInst.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

variable {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)

variable {R} {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
  {A : Set (LPart 𝔸 W T.Fml)}

section

variable (R) {Sg : SpecsD16 I} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

variable {𝓔 : CEffAlg9BA T} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}

theorem proof_raSafety_safeIn_iff (j : CJudg9BA T 𝓔) : j.SafeIn (raSafety R hSg) ↔ j.Safe := by
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact raPart_validReg_sc R
    | tot => exact raTot_validReg_sc R
  | lab μ L t M =>
    cases μ with
    | part => exact raPart_validLab_sc R
    | tot => exact raTot_validLab_sc R
  | eqReg b L r r' P => exact and_congr (raPart_validReg_sc R) (raPart_validReg_sc R)
  | eqLab b L t t' M => exact and_congr (raPart_validLab_sc R) (raPart_validLab_sc R)

theorem proof_raSafety_toSC : (raSafety R hSg).ToSC 𝓔 := fun j => (proof_raSafety_safeIn_iff R hSg j).1

end

variable (R) {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

theorem CDerOn9BA.proof_sound_ra_direct (E : Bool → EqSemD16 T) {Es : EffSemD16 I} {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens9BA Es Sg 𝓔)
    (hLaw : ∀ b, Rl b .law → (E b).Sat9BA Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound9BA Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg9BA T 𝓔} (h : CDerOn9BA Sg 𝓔 Ax Rl j) : CJudg9BA.RSafe R j := by
  have hin := CDerOn9BA.soundIn (raSafety R hSg) E (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg hG hLaw hK hDet hU hUN
    (fun _ _ μ => by
      cases μ with
      | part => exact raPart_roInv
      | tot => exact raTot_roInv)
    (fun _ => proof_raSafety_toSC R hSg) h
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact raPart_validReg.1 hin.1
    | tot => exact (rValidRegT_iff9BA R).2 ((raTot_validReg_sc R).1 hin.1)
  | lab μ L t M =>
    cases μ with
    | part => exact raPart_validLab.1 hin.1
    | tot => exact (rValidLabT_iff9BA R).2 ((raTot_validLab_sc R).1 hin.1)
  | eqReg b L r r' P =>
    have heq := hin (proof_raSafety_toSC R hSg)
    exact ⟨(rValidReg_iff9BA R).2 (CEqReg9BA.left (E := E b) heq),
      (rValidReg_iff9BA R).2 (CEqReg9BA.right (E := E b) heq)⟩
  | eqLab b L t t' M =>
    have heq := hin (proof_raSafety_toSC R hSg)
    exact ⟨(rValidLab_iff9BA R).2 (CEqLab9BA.left (E := E b) heq),
      (rValidLab_iff9BA R).2 (CEqLab9BA.right (E := E b) heq)⟩

end Ref

end SSA
