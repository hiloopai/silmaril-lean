module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.SoundEqRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.SafetyInst.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.RA.SafetyInstRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyInstRuns.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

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
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- What is valid in the RA relation is valid on runs. -/
theorem raSafety_toRuns (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) :
    Safety.Moded.ToRuns (Specified.Ref.raSafety R hSg) 𝓔 :=
  proof_raSafety_toRuns R hSg

/-- **(RA-T1) with the equality on runs**: a judgement derivable with the rules `Rl` has its
meaning in the moded relation of RA, with `E b` an equality on runs for the equations with the flag
`b`.  The hypotheses are those of `CDerOn.sound_ra_seg`, with those on the equalities on runs. -/
theorem CDerOn.sound_ra_runsSeg (E : Bool → EqSemRuns T) {Es : EffSem I}
    {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, Rl b .law → SC.EqSemRuns.Sat (E b) Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemInRunsSeg (Specified.Ref.raSafety R hSg) E Es :=
  CDerOn.proof_sound_ra_runsSeg R E hSg hG hA1 hLaw hK hDet hU hUN h

/-- A typing derivable with the rules `Rl` is valid in the RA model, with the equalities on
runs: the conclusion of `CDerOn.sound_ra_seg` at a typing. -/
theorem CDerOn.rsafe_ty_runsSeg (E : Bool → EqSemRuns T) {Es : EffSem I}
    {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, Rl b .law → SC.EqSemRuns.Sat (E b) Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (hj : j.IsTy) (h : CDerOn Sg.lift 𝓔 Ax Rl j) : CJudg.RSafe R j :=
  CDerOn.proof_rsafe_ty_runsSeg R E hSg hG hA1 hLaw hK hDet hU hUN hj h

end Ref

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **(RA-T1) at the standard model, with the equality on runs.** -/
theorem sound_ra_std_runsSeg {𝓔 : Ref.CEffAlg (Designated.SC.Std.thr 𝔸)} {Ax : CAx (Designated.SC.Std.thr 𝔸)}
    (E : Bool → EqSemRuns (Designated.SC.Std.thr 𝔸)) {Es : EffSem (Designated.SC.Std.model 𝔸)} {Rl : Bool → CRuleD16 → Prop}
    (hG : SC.EffGens Es (Designated.SC.Std.specs 𝔸) 𝓔)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, Rl b .law → SC.EqSemRuns.Sat (E b) Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg (Designated.SC.Std.thr 𝔸) 𝓔} (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl j) :
    j.SemInRunsSeg (Specified.Ref.raSafety (overT 𝔸) Designated.SC.Std.specs_valid) E Es :=
  Ref.CDerOn.sound_ra_runsSeg (overT 𝔸) E Designated.SC.Std.specs_valid hG hA1 hLaw hK hDet hU hUN h

end RAV

end SSA.Vff77e904
