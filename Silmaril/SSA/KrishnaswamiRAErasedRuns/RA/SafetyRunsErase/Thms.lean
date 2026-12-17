module

public import Silmaril.SSA.KrishnaswamiRAErasedRuns.RA.SafetyRunsErase.Defs
public import Silmaril.SSA.KrishnaswamiDetThruAll.Std.DetConv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRAErasedRuns.RA.SafetyRunsErase

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyRunsErase.lean
   Revision 63e9a0d7f722db5903860cc7a6fef1b6679a1658. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V63e9a0d7

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : _root_.SSA.RAV.Over I.Mt Mem)

section

variable {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
variable {𝓔 : CEffAlg T}

/-- The safety clauses agree for typings and for both endpoints of an equation. -/
theorem raRunsSafety_safeIn_iff (j : CJudg T 𝓔) :
    Specified.Ref.CJudg.SafeIn (raRunsSafety R hSg) j ↔ j.SafeRuns :=
  proof_raRunsSafety_safeIn_iff R hSg j

/-- Discharge the safety implication of the simultaneous order theorem. -/
theorem raRunsSafety_toRuns : (raRunsSafety R hSg).ToRuns 𝓔 :=
  fun j => (raRunsSafety_safeIn_iff R hSg j).1

/-- The safety, effect and equation clauses together have exactly their SC meaning. -/
theorem CJudg.semInOrder_raRuns {E : Bool → EqSemRuns T} {j : CJudg T 𝓔} :
    V4b3f8f5b.Ref.CJudg.SemInOrder (raRunsSafety R hSg) E j ↔ V4b3f8f5b.Ref.CJudg.SemOrder E j :=
  CJudg.proof_semInOrder_raRuns R hSg

end

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Soundness with partial validity by erasure. The total invariance premise is guarded
by membership of the rule, even for a partial conclusion. -/
theorem CDerOn.sound_ra_order_runs (E : Bool → EqSemRuns T) {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → V4b3f8f5b.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot T) .tot)
    {j : CJudg T 𝓔} (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax Rl j) :
    V4b3f8f5b.Ref.CJudg.SemInOrder (raRunsSafety R hSg) E j :=
  CDerOn.proof_sound_ra_order_runs R E hSg h𝓔 hnb hLaw hLe hDet hU hUN hRoT h

end Ref

namespace RAV
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open _root_.SSA.RAV _root_.SSA.Designated.RAV _root_.SSA.V63e9a0d7.Ref
open _root_.SSA.Designated.SC.Std

/-- The standard heap supplies action progress and validity of the specifications. -/
theorem sound_ra_order_runs_std {𝓔 : CEffAlg (thr 𝔸)} {Ax : CAx (thr 𝔸)}
    (E : Bool → EqSemRuns (thr 𝔸)) {Rl : Bool → CRuleD16 → Prop}
    (h𝓔 : 𝓔.ActValid)
    (hLaw : ∀ b, Rl b .law → V4b3f8f5b.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)
    {j : CJudg (thr 𝔸) 𝓔} (h : RunOrder.Ref.CDerOn (specs 𝔸).lift 𝓔 Ax Rl j) :
    V4b3f8f5b.Ref.CJudg.SemInOrder (Ref.raRunsSafety (overT 𝔸) specs_valid) E j :=
  Ref.CDerOn.sound_ra_order_runs (overT 𝔸) E specs_valid h𝓔 not_blocked hLaw hLe hDet
    hU hUN hRoT h

/-- With standard effects, laws and run equality, only full uniformity and
total read-only invariance remain as enabled-rule hypotheses. -/
theorem sound_ra_order_runs_std_det {Rl : Bool → CRuleD16 → Prop}
    (hU : ∀ b, Rl b .fixUnif → (poolEqRuns 𝔸).Unif)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)
    {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl j) :
    V4b3f8f5b.Ref.CJudg.SemInOrder (Ref.raRunsSafety (overT 𝔸) specs_valid)
      (fun _ => poolEqRuns 𝔸) j :=
  (CJudg.semInOrder_raRuns (overT 𝔸) specs_valid).2
    (Vb0560279.SC.Std.CDerOn.soundOrder_std_det hU hRoT h)

end RAV

end SSA.V63e9a0d7

namespace SSA.Ref
export _root_.SSA.V63e9a0d7.Ref
  (raRuns raSectRuns raRuns_validAt_iff raPart_validAt_runs raRuns_sub_leRet
   raRunsSafetyPart raRunsSafety raRuns_validReg_sc raRuns_validLab_sc
   raRunsSafety_safeIn_iff raRunsSafety_toRuns raRuns_roInvAtR raTot_roInvAtR)
end SSA.Ref

namespace SSA.Ref.CJudg
export _root_.SSA.V63e9a0d7.Ref.CJudg (semInOrder_raRuns)
end SSA.Ref.CJudg

namespace SSA.Ref.CDerOn
export _root_.SSA.V63e9a0d7.Ref.CDerOn (sound_ra_order_runs)
end SSA.Ref.CDerOn

namespace SSA.RAV
export _root_.SSA.V63e9a0d7.RAV (sound_ra_order_runs_std sound_ra_order_runs_std_det)
end SSA.RAV
