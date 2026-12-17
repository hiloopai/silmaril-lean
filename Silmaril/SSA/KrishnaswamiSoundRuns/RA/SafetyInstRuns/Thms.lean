module

public import Silmaril.SSA.KrishnaswamiRunOrder.RA.SafetyInst.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Conc.SoundEqRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiSoundRuns.RA.SafetyInstRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInstRuns.lean
   Revision bef04c9a2dff898a97acce06c42bdf1cdf917c57.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-sound-runs.md. -/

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
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- The RA relation implies the SC safety clause on runs via its structural SC interpretation. -/
theorem _root_.SSA.Specified.Ref.raSafety_toRuns (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) :
    (Specified.Ref.raSafety R hSg).ToRuns 𝓔 :=
  Specified.Ref.proof_sr_raSafety_toRuns R hSg

/-- Use RA safety for typings and an SC run equality for equations. -/
theorem CDerOn.sound_ra_runs (E : Bool → EqSemRuns T) {Es : EffSem I}
    {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hLaw : ∀ b, Rl b .law → (E b).Sat Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemInRuns (Specified.Ref.raSafety R hSg) E Es :=
  CDerOn.proof_sr_sound_ra_runs R E hSg hG hLaw hK hDet hU hUN h

/-- A typing in either mode is RA-safe under the parametric effect and equality hypotheses. -/
theorem CDerOn.rsafe_ty_runs (E : Bool → EqSemRuns T) {Es : EffSem I}
    {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hLaw : ∀ b, Rl b .law → (E b).Sat Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (hj : j.IsTy) (h : CDerOn Sg.lift 𝓔 Ax Rl j) : CJudg.RSafe R j :=
  CDerOn.proof_sr_rsafe_ty_runs R E hSg hG hLaw hK hDet hU hUN hj h

end Ref

namespace RAV

open _root_.SSA.RAV _root_.SSA.Designated.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open _root_.SSA.RunOrder.Ref

/-- Specialize the RA interpretation with parametric effects to the standard heap. -/
theorem sound_ra_runs_std {𝓔 : CEffAlg (Designated.SC.Std.thr 𝔸)} {Ax : CAx (Designated.SC.Std.thr 𝔸)}
    (E : Bool → EqSemRuns (Designated.SC.Std.thr 𝔸)) {Es : EffSem (Designated.SC.Std.model 𝔸)}
    {Rl : Bool → CRuleD16 → Prop}
    (hG : EffGens Es (Designated.SC.Std.specs 𝔸) 𝓔)
    (hLaw : ∀ b, Rl b .law → (E b).Sat Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg (Designated.SC.Std.thr 𝔸) 𝓔} (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl j) :
    j.SemInRuns (Specified.Ref.raSafety (overT 𝔸) Designated.SC.Std.specs_valid) E Es :=
  Ref.CDerOn.sound_ra_runs (overT 𝔸) E Designated.SC.Std.specs_valid hG hLaw hK hDet hU hUN h

end RAV

end SSA.RunOrder

namespace SSA.Ref
export _root_.SSA.Specified.Ref (raSafety_toRuns)
end SSA.Ref

namespace SSA.Ref.CDerOn
export _root_.SSA.RunOrder.Ref.CDerOn (sound_ra_runs rsafe_ty_runs)
end SSA.Ref.CDerOn

namespace SSA.RAV
export _root_.SSA.RunOrder.RAV (sound_ra_runs_std)
end SSA.RAV
