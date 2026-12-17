module

public import Silmaril.SSA.KrishnaswamiStartedRA.SafetyRunsTotCl.Defs
public import Silmaril.SSA.KrishnaswamiSoundIn.SC.Conc.SoundRunsOrder.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStartedRA.Sound

/-!
# Guarded soundness on RA holdings

[**Neel Krishnaswami**](../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/RA/SafetyRunsTotCl.lean` at
`933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
See the [guarded RA guide](../../../../docs/ssa/ssa-v2/krishnaswami-started-ra.md).
-/

public section

namespace SSA.V933cfb5a.Ref

open Designated
open Designated.Ref hiding CJudg CEffAlg
open Designated.SC Nom SepAlg
open Vff77e904.Ref (CJudg CEffAlg)
open V5f8fd950.Ref (scTotCl)
open V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open SSA.Ref (CRuleD16)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : SSA.RAV.Over I.Mt Mem)

section

variable {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T}

/-- Partial typings and both sides of equations are valid on SC runs. -/
theorem raRunsTotClSafety_toRunsPart : V8360033b.Ref.Safety.Moded.ToRunsPart (raRunsTotClSafety R hSg) 𝓔 :=
  Proofs.raRunsTotClSafety_toRunsPart R hSg

/-- A total premise at the RA relation is a premise at the guarded SC relation. -/
theorem raTotCl_safeT (j : CJudg T 𝓔)
    (hj : V8360033b.Ref.CJudg.SafeT ((raRunsTotClSafety R hSg).rel .tot).toSafeRel j) :
    V8360033b.Ref.CJudg.SafeT (scTotCl T) j :=
  Proofs.raTotCl_safeT R hSg j hj

end

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Joint soundness with the law and determinism premises at the guarded SC closure. -/
theorem CDerOn.sound_ra (E : Bool → EqSemRuns T) {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → SatOrderIn (E b) 𝓔 Ax (scTotCl T) b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → DetSoundOrderIn (E b) (scTotCl T))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : Va743ddf4.Ref.CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemIn (raRunsTotClSafety R hSg) E :=
  Proofs.CDerOn.sound_ra R E hSg h𝓔 hnb hLaw hLe hDet hU hUN h

end SSA.V933cfb5a.Ref
