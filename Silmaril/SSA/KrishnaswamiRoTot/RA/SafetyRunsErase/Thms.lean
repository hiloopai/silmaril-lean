module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.Comparison.Thms
public import Silmaril.SSA.KrishnaswamiTotalMode.RA.Thms

/-!
# Level soundness when the total rule is disabled

[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/RA/SafetyRunsErase.lean` at `8f0221eb387cd6d8c28889dfcb8d7a257952d98c`.
See the [RA guide](../../../../../docs/ssa/ssa-v2/krishnaswami-ro-tot-ra.md) for the rule sets and names.
-/

public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open Designated.SC.Std (thr specs specs_valid poolEqRuns ax model not_blocked)
open Vff77e904.SC.Std (eff)
open _root_.SSA.V029ee33c.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- With total read-only invariance disabled, use the previous level soundness theorem. -/
theorem CDerOn.sound_ra_lvl (E : Bool → EqSemRuns T) {Rl : Bool → CRule → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN) (hRT : ¬ Rl false .roInvTot)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemIn (V63e9a0d7.Ref.raRunsSafety R hSg) E :=
  TotalMode.Ref.CDerOn.sound_ra_lvl R E (Rl := fun b c => Rl b (CRule.ofPrevious c))
    hSg h𝓔 hnb hLaw hLe hDet hU hUN (CDerOn.toPrevious hRT h)

end Ref

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Level soundness for a chosen equation semantics and effects on the standard model. -/
theorem sound_ra_std_ofLaws_lvl {𝓔 : Ref.CEffAlg (thr 𝔸)} {Ax : CAx (thr 𝔸)}
    (E : Bool → EqSemRuns (thr 𝔸)) {Rl : Bool → CRule → Prop}
    (h𝓔 : 𝓔.ActValid)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN) (hRT : ¬ Rl false .roInvTot)
    {j : CJudg (thr 𝔸) 𝓔} (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl j) :
    j.SemIn (V63e9a0d7.Ref.raRunsSafety (overT 𝔸) specs_valid) E :=
  Ref.CDerOn.sound_ra_lvl (overT 𝔸) E specs_valid h𝓔 not_blocked hLaw hLe hDet
    hU hUN hRT h

/-- Interpret a standard derivation on runs with RA safety and SC pool equations. -/
theorem sound_ra_std_lvl {Rl : Bool → CRule → Prop}
    (hU : ∀ b, Rl b .fixUnif → (poolEqRuns 𝔸).Unif) (hRT : ¬ Rl false .roInvTot)
    {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl j) :
    j.SemIn (V63e9a0d7.Ref.raRunsSafety (overT 𝔸) specs_valid) fun _ => poolEqRuns 𝔸 :=
  TotalMode.RAV.sound_ra_std_lvl (Rl := fun b c => Rl b (CRule.ofPrevious c))
    hU (CDerOn.toPrevious hRT h)

end RAV

end SSA.V029ee33c
