module

public import Silmaril.SSA.KrishnaswamiTotalSound.Conc.TotClSound.Defs
public import Silmaril.SSA.KrishnaswamiHereditaryLaws.Conc.TotClSafety.Thms
public import Silmaril.SSA.KrishnaswamiTotalSound.Conc.EqPoolRunsLaw.Thms
public import Silmaril.SSA.KrishnaswamiSoundIn.SC.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryDiv.Thread.PoolTotClDiv.Thms
public import Silmaril.SSA.KrishnaswamiTotalSound.Conc.EqPoolRunsFork.Thms
public import Silmaril.SSA.KrishnaswamiTotalSound.Thread.DetThruAll.Thms
import Silmaril.Proofs.SSA.KrishnaswamiTotalSound.Conc.TotClSound

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Conc/TotClSound.lean` at
`aa55df56b101537cecd84b3411535fad12ca07fb`.
See the [hereditary soundness guide](../../../../../docs/ssa/ssa-v2/krishnaswami-total-sound.md).
-/

public section

namespace SSA.Vaa55df56

open _root_.SSA.Designated
open _root_.SSA.Designated.Ref hiding CJudg CEffAlg CLaw
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref (CJudg CEffAlg PoolThreadLawsRuns PoolRoLawsOrder)
open _root_.SSA.Ref (CRuleD16 PoolInnerLawsRuns PoolRoLawsTrees scRunsTotClSafety scTotCl)
open _root_.SSA.V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- The partial typing premises and both sides of equations are valid on runs. -/
theorem scRunsTotClSafety_toRunsPart (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) :
    V8360033b.Ref.Safety.Moded.ToRunsPart (scRunsTotClSafety hE hI hW1 hL hSg) 𝓔 :=
  Proofs.Ref.scRunsTotClSafety_toRunsPart hE hI hW1 hL hSg

/-- Instantiate the joint induction with hereditary total validity, order effects and
the selected equations on runs. Each rule obligation is indexed by its enabling flag. -/
theorem CDerOn.soundIn_totCl (E : Bool → EqSemRuns T) {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → SatOrderIn (E b) 𝓔 Ax (scTotCl T) b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → DetSoundOrderIn (E b) (scTotCl T))
    (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : Va743ddf4.Ref.CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemIn (scRunsTotClSafety hE hI hW1 hL hSg) E :=
  Proofs.Ref.CDerOn.soundIn_totCl E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU hUN h

/-- Pool equality satisfies the determinism rule with hereditary total validity.
Nondivergence at fitting starts suffices for the reverse order. -/
theorem _root_.SSA.Vaa55df56.SC.EqSemRuns.pool_detSoundOrderIn_totCl
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) :
    DetSoundOrderIn (EqSemRuns.pool T hE hI hW1 hL) (scTotCl T) :=
  Proofs.SC.EqSemRuns.pool_detSoundOrderIn_totCl hE hI hW1 hL hnb

/-- Read-only hereditary termination supplies discard. The two fork laws use `hLoc`. -/
theorem poolTotLaws_totCl (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hRo : PoolRoLawsTrees T)
    (hLoc : TotClLocalEnds T) : PoolTotLaws T 𝓔 (scTotCl T) :=
  Proofs.Ref.poolTotLaws_totCl hE hI hW1 hL hnb hRo hLoc

/-- Pool equality satisfies the laws with hereditary total premises, given the
stated pool laws and local triple hypothesis. -/
theorem satOrderIn_totCl_ofPool (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hThr : PoolThreadLawsRuns T 𝓔)
    (hRoO : PoolRoLawsOrder T 𝓔) (hRo : PoolRoLawsTrees T) (hIn : PoolInnerLawsRuns T Ax)
    (hLoc : TotClLocalEnds T) (b : Bool) :
    SatOrderIn (EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax (scTotCl T) b :=
  satOrderIn_ofPool hE hI hW1 hL hThr hRoO (poolTotLaws_totCl hE hI hW1 hL hnb hRo hLoc) hIn b

end Ref
end SSA.Vaa55df56
