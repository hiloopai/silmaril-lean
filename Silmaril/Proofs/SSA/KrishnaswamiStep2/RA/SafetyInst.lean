module

public import Silmaril.SSA.KrishnaswamiOpSpecs.RA.SafetyInst.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.Typed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInst.lean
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

variable {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)

variable {R} {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
  {A : Set (LPart 𝔸 W T.Fml)}

section

variable (R) {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

variable {𝓔 : CEffAlg T} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

theorem proof_raSafety_safeIn_iff (j : CJudg T 𝓔) : j.SafeIn (Specified.Ref.raSafety R hSg) ↔ j.SafeByThread := by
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

theorem proof_raSafety_toSC : Safety.Moded.ToSC (Specified.Ref.raSafety R hSg) 𝓔 := fun j => (proof_raSafety_safeIn_iff R hSg j).1

end

variable (R) {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.proof_sound_ra_seg (E : Bool → EqSem T) {Es : EffSem I} {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, Rl b .law → SC.EqSem.Sat (E b) Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : CJudg.RSafe R j := by
  have hin := CDerOn.soundIn_seg (Specified.Ref.raSafety R hSg) E (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg hG hA1 hLaw hK hDet hU hUN
    (fun _ _ μ => by
      cases μ with
      | part => exact SafeRel.RoInv.toAt raPart_roInv _
      | tot => exact SafeRel.RoInv.toAt raTot_roInv _)
    (fun _ => proof_raSafety_toSC R hSg) h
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
    have heq := hin (proof_raSafety_toSC R hSg)
    exact ⟨(rValidReg_iff R).2 (CEqReg.left (E := E b) heq),
      (rValidReg_iff R).2 (CEqReg.right (E := E b) heq)⟩
  | eqLab b L t t' M =>
    have heq := hin (proof_raSafety_toSC R hSg)
    exact ⟨(rValidLab_iff R).2 (CEqLab.left (E := E b) heq),
      (rValidLab_iff R).2 (CEqLab.right (E := E b) heq)⟩

end Ref

end SSA.Vff77e904
