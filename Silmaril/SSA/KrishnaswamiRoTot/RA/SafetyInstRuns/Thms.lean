module

public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.SoundEqRuns.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.RA.SafetyInst.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.SafetyInstRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.RA.SafetyInstRuns

/-!
# Equations on runs with threadwise safety

[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/RA/SafetyInstRuns.lean` at `8f0221eb387cd6d8c28889dfcb8d7a257952d98c`.
See the [RA guide](../../../../../docs/ssa/ssa-v2/krishnaswami-ro-tot-ra.md) for the rule sets and names.
-/

public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open Designated.SC.Std (model specs specs_valid thr)
open _root_.SSA.V029ee33c.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Interpret equations on runs and effects on segments. Both read-only rules are allowed. -/
theorem CDerOn.sound_ra_runsSeg (E : Bool → EqSemRuns T) {Es : EffSem I}
    {Rl : Bool → CRule → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.Sat (E b) Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hEE : ¬ Rl true .eqEffectReg ∧ ¬ Rl true .eqEffectLab)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax Rl j) : j.SemInRunsSeg (Specified.Ref.raSafety R hSg) E Es :=
  CDerOn.proof_sound_ra_runsSeg R E hSg hG hA1 hLaw hK hEE hDet hU hUN h

/-- A typing in either mode gives RA safety in that mode. -/
theorem CDerOn.rsafe_ty_runsSeg (E : Bool → EqSemRuns T) {Es : EffSem I}
    {Rl : Bool → CRule → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Vff77e904.SC.EffGens Es Sg 𝓔)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.Sat (E b) Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hEE : ¬ Rl true .eqEffectReg ∧ ¬ Rl true .eqEffectLab)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (hj : j.IsTy) (h : CDerOn Sg.lift 𝓔 Ax Rl j) : Vff77e904.Ref.CJudg.RSafe R j :=
  CDerOn.proof_rsafe_ty_runsSeg R E hSg hG hA1 hLaw hK hEE hDet hU hUN hj h

end Ref

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The mixed runs and segments theorem at the standard model. -/
theorem sound_ra_std_runsSeg {𝓔 : Ref.CEffAlg (thr 𝔸)} {Ax : CAx (thr 𝔸)}
    (E : Bool → EqSemRuns (thr 𝔸)) {Es : EffSem (model 𝔸)} {Rl : Bool → CRule → Prop}
    (hG : Vff77e904.SC.EffGens Es (specs 𝔸) 𝓔)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.Sat (E b) Es 𝓔 Ax b)
    (hK : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).KeepsEff Es)
    (hEE : ¬ Rl true .eqEffectReg ∧ ¬ Rl true .eqEffectLab)
    (hDet : ∀ b, Rl b .det → (E b).DetSound Es) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg (thr 𝔸) 𝓔} (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl j) :
    j.SemInRunsSeg (Specified.Ref.raSafety (overT 𝔸) specs_valid) E Es :=
  Ref.CDerOn.sound_ra_runsSeg (overT 𝔸) E specs_valid hG hA1 hLaw hK hEE hDet hU hUN h

end RAV

end SSA.V029ee33c
