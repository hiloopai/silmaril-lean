module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.TotClSound.Thms
public import Silmaril.SSA.KrishnaswamiStartedSC.Std.TotCl.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/TotCl.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std
open V029ee33c.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section SoundTotCl

variable {R : Bool → CRule → Prop}
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)

include hU

theorem CDerOn.proof_sound_std {j : CJudg (thr 𝔸) (Vff77e904.SC.Std.eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R j) : V933cfb5a.Ref.CJudg.Sem (fun _ => poolEqRuns 𝔸) j :=
  V029ee33c.Ref.CDerOn.sound _ SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
    not_blocked (fun b _ => V933cfb5a.SC.Std.satOrderIn_totCl_std b)
    (fun _ _ => SSA.SC.EqSemRuns.pool_inOrder SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16)
    (fun _ _ => V933cfb5a.SC.Std.detSoundOrderIn_totCl_std) hU
    (fun _ _ => SSA.SC.EqSemRuns.pool_unifN _ SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16) h

theorem CEq.proof_sound_std {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CEqJ.judg b j)) : j.HoldsRuns (poolEqRuns 𝔸) := by
  have h' := CDerOn.proof_sound_std hU h
  cases j with
  | reg L r r' P => exact h'
  | lab L t t' M => exact h'

end SoundTotCl

end SSA.V029ee33c.SC.Std
