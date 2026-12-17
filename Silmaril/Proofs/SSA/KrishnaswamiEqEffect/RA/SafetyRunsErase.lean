module

public import Silmaril.SSA.KrishnaswamiEqEffect.RA.SafetyInstOrder.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.DetConv.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.SafetyRunsErase.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/RA/SafetyRunsErase.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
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

variable (R) {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.proof_sound_ra (E : Bool → EqSemRuns T) {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemIn (V63e9a0d7.Ref.raRunsSafety R hSg) E :=
  CDerOn.soundIn (V63e9a0d7.Ref.raRunsSafety R hSg) E (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hnb hLaw hLe hDet
    hU hUN
    (fun _ _ => V63e9a0d7.Ref.raRuns_roInvAtR)
    (Vff77e904.Ref.raRunsSafety_toRuns R hSg) h

end Ref

end SSA.Va743ddf4
