module

public import Silmaril.SSA.KrishnaswamiStep2.Std.SoundRunsOrderLaws.Thms
public import Silmaril.SSA.KrishnaswamiTotalSound.Conc.TotClSound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiTotalSound.Std.TotCl

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Std/TotCl.lean` at
`aa55df56b101537cecd84b3411535fad12ca07fb`.
See the [hereditary soundness guide](../../../../../docs/ssa/ssa-v2/krishnaswami-total-sound.md).
-/

public section

namespace SSA.Vaa55df56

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

/-- The standard pool satisfies the determinism rule with hereditary total premises. -/
theorem detSoundOrderIn_totCl_std : DetSoundOrderIn (poolEqRuns 𝔸) (scTotCl (thr 𝔸)) :=
  Proofs.SC.Std.detSoundOrderIn_totCl_std (𝔸 := 𝔸)

/-- At either flag the standard laws use the local triple hypothesis. -/
theorem satOrderIn_totCl_std (hLoc : TotClLocalEnds (thr 𝔸)) (b : Bool) :
    SatOrderIn (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) (scTotCl (thr 𝔸)) b :=
  Proofs.SC.Std.satOrderIn_totCl_std hLoc b

/-- Standard joint soundness. Local triples and uniformity for each enabled
`fixUnif` flag are premises. -/
theorem CDerOn.sound_std_totCl
    {R : Bool → CRuleD16 → Prop} (hLoc : TotClLocalEnds (thr 𝔸))
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : Va743ddf4.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    j.SemIn (scRunsTotClSafety equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid)
      fun _ => poolEqRuns 𝔸 :=
  Proofs.SC.Std.CDerOn.sound_std_totCl hLoc hU h

/-- A derivable total region has hereditary total validity and its effect on the
order, under the same two premises. -/
theorem CDerOn.regT_std_totCl
    {R : Bool → CRuleD16 → Prop} (hLoc : TotClLocalEnds (thr 𝔸))
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {r : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : Va743ddf4.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .tot L r P ε)) :
    (scTotCl (thr 𝔸)).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  CDerOn.sound_std_totCl hLoc hU h

end SC.Std
end SSA.Vaa55df56
