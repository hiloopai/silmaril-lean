module

public import Silmaril.SSA.KrishnaswamiRoTot.RA.ReadOnly.Thms

/-!
# Guarded RA soundness with both read-only rules

[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/RA/SafetyRunsTotCl.lean` at `8f0221eb387cd6d8c28889dfcb8d7a257952d98c`.
See the [RA guide](../../../../../docs/ssa/ssa-v2/krishnaswami-ro-tot-ra.md) for the rule sets and names.
-/

public section

namespace SSA.V029ee33c.Ref.Proofs

open Designated
open Designated.Ref hiding CJudg CEffAlg
open Designated.SC Nom SepAlg
open Vff77e904.Ref (CJudg CEffAlg)
open V5f8fd950.Ref (scTotCl)
open V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : SSA.RAV.Over I.Mt Mem)

open V63e9a0d7.Ref (raRuns_roInvAtR)

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.sound_ra (E : Bool → EqSemRuns T) {Rl : Bool → CRule → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → SatOrderIn (E b) 𝓔 Ax (scTotCl T) b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → DetSoundOrderIn (E b) (scTotCl T))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : V029ee33c.Ref.CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemIn (raRunsTotClSafety R hSg) E :=
  V029ee33c.Ref.CDerOn.soundIn (raRunsTotClSafety R hSg) E (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hnb
    (fun b hb => SatOrderIn.anti (raTotCl_safeT R hSg) (hLaw b hb)) hLe
    (fun b hb => DetSoundOrderIn.anti
      (fun {_ _ _ _ _ _} ht => (raTotCl_validReg_sc R).1 ht) (hDet b hb))
    hU hUN
    (fun _ => raRuns_roInvAtR) (fun _ => raTotCl_roInvTotAtR R)
    (raRunsTotClSafety_toRunsPart R hSg) h

end SSA.V029ee33c.Ref.Proofs
