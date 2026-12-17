module

public import Silmaril.SSA.KrishnaswamiSoundIn.SC.Conc.TotalMode.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.SoundRunsOrder.Thms
import Silmaril.Proofs.SSA.KrishnaswamiSoundIn.SC.Conc.SoundRunsOrder

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Conc/SoundRunsOrder.lean` at
`8360033b656a3b51a45fcdc93550dac5f49a034f`.
See the [total-mode guide](../../../../../../docs/ssa/ssa-v2/krishnaswami-sound-in.md).
-/

@[expose] public section

namespace SSA.V8360033b

open _root_.SSA.Designated
open _root_.SSA.Designated.Ref hiding CJudg CEffAlg CLaw
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Krishnaswami’s joint induction on derivability with the selected rules.
Total typings, including the premises of laws and determinism, use the
total relation of 𝒮. Equalities and effects are still read on runs.
Effect transfer requires order inclusion at the premise flag. -/
theorem CDerOn.soundIn (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSemRuns T)
    {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → SC.EqSemRuns.SatOrderIn (E b) 𝓔 Ax (𝒮.rel .tot).toSafeRel b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → SC.EqSemRuns.DetSoundOrderIn (E b) (𝒮.rel .tot).toSafeRel)
    (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, R b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (𝒮.rel .part).toSafeRel .part)
    (h𝒮 : Safety.Moded.ToRunsPart 𝒮 𝓔)
    {j : CJudg T 𝓔} (h : Va743ddf4.Ref.CDerOn Sg.lift 𝓔 Ax R j) : j.SemIn 𝒮 E :=
  Proofs.CDerOn.soundIn 𝒮 E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU hUN hRo h𝒮 h

/-- SC soundness with the original total relation. The conclusion and the
premises of the historical theorem at a743ddf4 are unchanged. -/
theorem CDerOn.sound (E : Bool → EqSemRuns T) {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b))
    (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : Va743ddf4.Ref.CDerOn Sg.lift 𝓔 Ax R j) : j.Sem E :=
  Proofs.CDerOn.sound E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU hUN h

end Ref
end SSA.V8360033b
