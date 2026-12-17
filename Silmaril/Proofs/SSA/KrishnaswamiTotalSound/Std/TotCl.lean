module

public import Silmaril.SSA.KrishnaswamiStep2.Std.SoundRunsOrderLaws.Thms
public import Silmaril.SSA.KrishnaswamiTotalSound.Conc.TotClSound.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Std/TotCl.lean` at
`aa55df56b101537cecd84b3411535fad12ca07fb`.
See the [hereditary soundness guide](../../../../../docs/ssa/ssa-v2/krishnaswami-total-sound.md).
-/

public section

namespace SSA.Vaa55df56.Proofs

open _root_.SSA.Designated
open _root_.SSA.Designated.Ref hiding CJudg
open _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std hiding eff
open _root_.SSA.Vff77e904.Ref (CJudg poolThreadLawsRuns)
open _root_.SSA.Ref (CRuleD16 scRunsTotClSafety scTotCl)
open _root_.SSA.Vaa55df56.Ref (TotClLocalEnds satOrderIn_totCl_ofPool)
open _root_.SSA.V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open _root_.SSA.Vff77e904.SC.Std (eff eff_actValid poolForkLawsRuns_std poolRoLawsOrder_std)
open _root_.SSA.Std (equivariantD16 noInventD16 localActD16 sigD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem detSoundOrderIn_totCl_std : DetSoundOrderIn (poolEqRuns 𝔸) (scTotCl (thr 𝔸)) :=
  Vaa55df56.SC.EqSemRuns.pool_detSoundOrderIn_totCl equivariantD16 noInventD16 Heap.w1
    localActD16 not_blocked

theorem satOrderIn_totCl_std (hLoc : TotClLocalEnds (thr 𝔸)) (b : Bool) :
    SatOrderIn (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) (scTotCl (thr 𝔸)) b :=
  satOrderIn_totCl_ofPool equivariantD16 noInventD16 Heap.w1
    localActD16 not_blocked
    (poolThreadLawsRuns equivariantD16 Heap.w1 poolForkLawsRuns_std) poolRoLawsOrder_std
    SSA.SC.Std.poolRoLawsTrees_std (V4b3f8f5b.SC.Std.poolInnerLawsRuns_std 𝔸) hLoc b

theorem CDerOn.sound_std_totCl
    {R : Bool → CRuleD16 → Prop} (hLoc : TotClLocalEnds (thr 𝔸))
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : Va743ddf4.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    j.SemIn (scRunsTotClSafety equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid)
      fun _ => poolEqRuns 𝔸 :=
  Vaa55df56.Ref.CDerOn.soundIn_totCl _ equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
    (eff_actValid 𝔸) not_blocked (fun b _ => satOrderIn_totCl_std hLoc b)
    (fun _ _ => EqSemRuns.pool_inOrder equivariantD16 noInventD16 Heap.w1 localActD16)
    (fun _ _ => detSoundOrderIn_totCl_std) hU
    (fun _ _ => EqSemRuns.pool_unifN _ equivariantD16 noInventD16 Heap.w1 localActD16) h

end SC.Std
end SSA.Vaa55df56.Proofs
