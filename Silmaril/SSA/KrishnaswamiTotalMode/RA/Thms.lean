module

public import Silmaril.SSA.KrishnaswamiTotalMode.RA.Defs
public import Silmaril.SSA.KrishnaswamiTotalMode.SC.Thms
public import Silmaril.SSA.KrishnaswamiSoundIn.RA.SafetyRunsErase.Thms
public import Silmaril.SSA.KrishnaswamiNoUnifEnds.RA.AdequacyRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiTotalMode.RA.Judg
import Batteries.Tactic.Alias

/-!
# Release–acquire soundness at Decision 76

The plain names select hereditary SC total validity through erasure.
The `_lvl` forms preserve the previous level reading.
The closed RA triples in `AdequacyRuns` still use that level reading.

[**Neel Krishnaswami**](../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/RA/SafetyRunsTotCl.lean` at
`1fa142a65bbc71a2af6027c6ee2c1b26ea4eb172`.
See the [RA guide](../../../../docs/ssa/ssa-v2/krishnaswami-ra-total-mode.md).
-/

public section

namespace SSA.TotalMode.Ref

open Designated
open Designated.Ref hiding CJudg CEffAlg
open Designated.SC Nom SepAlg
open V8360033b.Ref.Safety.Moded (ToRunsPart)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : SSA.RAV.Over I.Mt Mem)
  {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  {𝓔 : TotalMode.Ref.CEffAlg T}

/-- Erasure preserves and reflects the selected safety clause of every judgement. -/
theorem raRunsTotClSafety_safeIn_iff (j : CJudg T 𝓔) :
    j.SafeIn (raRunsTotClSafety R hSg) ↔ TotalMode.Ref.CJudg.Safe j :=
  Proofs.raRunsTotClSafety_safeIn_iff R hSg j

/-- At either flag the equation semantics is unchanged. Typings use hereditary safety. -/
theorem CJudg.semIn_raRunsTotCl {E : Bool → EqSemRuns T} {j : CJudg T 𝓔} :
    j.SemIn (raRunsTotClSafety R hSg) E ↔ TotalMode.Ref.CJudg.Sem E j :=
  Proofs.CJudg.semIn_raRunsTotCl R hSg

/-- Partial typings and both sides of equations are valid on SC runs. -/
theorem raRunsTotClSafety_toRunsPart : ToRunsPart (raRunsTotClSafety R hSg) 𝓔 :=
  Proofs.raRunsTotClSafety_toRunsPart R hSg

/-- Transport total typing premises to the hereditary relation on SC parts. -/
theorem raTotCl_safeT (j : CJudg T 𝓔)
    (hj : TotalMode.Ref.CJudg.SafeT ((raRunsTotClSafety R hSg).rel .tot).toSafeRel j) :
    TotalMode.Ref.CJudg.SafeT (scTotCl T) j :=
  Proofs.raTotCl_safeT R hSg j hj

open SSA.Ref (CRuleD16)
open V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Joint RA soundness. Law and determinism premises use hereditary SC validity.
Each equation obligation is gated by its rule and flag. -/
theorem CDerOn.sound_ra (E : Bool → EqSemRuns T) {Rl : Bool → CRuleD16 → Prop}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → SatOrderIn (E b) 𝓔 Ax (scTotCl T) b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → DetSoundOrderIn (E b) (scTotCl T))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : TotalMode.Ref.CDerOn Sg.lift 𝓔 Ax Rl j) :
    j.SemIn (raRunsTotClSafety R hSg) E :=
  (CJudg.semIn_raRunsTotCl R hSg).2
    (TotalMode.Ref.CDerOn.sound E (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
      (mach_localAct_of_over R) hSg h𝓔 hnb hLaw hLe hDet hU hUN h)

end SSA.TotalMode.Ref

namespace SSA.TotalMode.RAV

open Designated.SC.Std (poolEqRuns thr specs specs_valid ax)
open Vff77e904.SC.Std (eff)
open SSA.RAV (overT)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Standard soundness with SC pool equality on runs and hereditary total safety through
erasure. Full uniformity is required only at flags enabling `fixUnif`. -/
theorem sound_ra_std {Rl : Bool → SSA.Ref.CRuleD16 → Prop}
    (hU : ∀ b, Rl b .fixUnif → (poolEqRuns 𝔸).Unif)
    {j : Ref.CJudg (thr 𝔸) (eff 𝔸)}
    (h : Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl j) :
    j.SemIn (Ref.raRunsTotClSafety (overT 𝔸) specs_valid) fun _ => poolEqRuns 𝔸 :=
  (Ref.CJudg.semIn_raRunsTotCl (overT 𝔸) specs_valid).2 (TotalMode.SC.Std.CDerOn.sound_std hU h)

end SSA.TotalMode.RAV

/-! ## Level names from `SafetyRunsErase` -/

namespace SSA.TotalMode

namespace Ref

export V63e9a0d7.Ref (raRuns raSectRuns raRuns_validAt_iff raPart_validAt_runs raRuns_sub_leRet
  raRunsSafetyPart raRunsSafety raRuns_validReg_sc raRuns_validLab_sc raRuns_roInvAtR raTot_roInvAtR)
export Vff77e904.Ref (raRunsSafety_safeIn_iff raRunsSafety_toRuns)

namespace CJudg
export Vff77e904.Ref.CJudg (semIn_raRuns)
end CJudg

/-- Level soundness uses the revised induction and the level premises of laws and determinism. -/
alias CDerOn.sound_ra_lvl := V8360033b.Ref.CDerOn.sound_ra

end Ref

namespace RAV

/-- Level soundness for a chosen effect algebra, axioms and equations on the standard heap. -/
alias sound_ra_std_ofLaws_lvl := Va743ddf4.RAV.sound_ra_std_ofLaws

/-- The standard level reading requires full uniformity only where enabled. -/
alias sound_ra_std_lvl := Va743ddf4.RAV.sound_ra_std

end RAV
end SSA.TotalMode

/-! ## Closed programs from `AdequacyRuns` -/

namespace SSA.TotalMode

namespace Ref
export Vccc6d3b1.Ref (scRuns_validRuns_exit scRuns_run_triple_ra raRuns_run_triple_ra scRuns_exits_frame_ra)

namespace CDerOn
export Va743ddf4.Ref.CDerOn (run_triple_ra run_tripleTotal_ra)
end CDerOn
end Ref

namespace RAV
export Va743ddf4.RAV (run_triple_std_ofLaws run_triple_std run_tripleTotal_std)
export V48b69ab8.RAV (run_triple_std_noUnif)
end RAV

end SSA.TotalMode
