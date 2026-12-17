module

public import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundRunsOrder.lean
   Revision 91606423ed9193770e48350c67aa21fd6071f21c.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-sound-runs.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg _root_.SSA.Designated.Ref
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {R : Bool → CRuleD16 → Prop}
  (hDS : DetSeq (thr 𝔸)) (hDF : DetLoop (thr 𝔸))
  (hLaw : ∀ b, R b .law → (poolEqRuns 𝔸).SatOrder (eff 𝔸) (ax 𝔸) b)
  (hDet : ∀ b, R b .det → (poolEqRuns 𝔸).DetSoundOrder)
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
  (hRoT : ∀ b, R b .roInv → (scTot (thr 𝔸)).RoInvAtR .tot)

include hDS hDF hLaw hDet hU hRoT

theorem CDerOn.proof_sr_soundOrder_std {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    j.SemOrder fun _ => poolEqRuns 𝔸 :=
  _root_.SSA.RunOrder.Ref.CDerOn.sem_pool_order SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    not_blocked hDS hDF hLaw hDet hU hRoT h

theorem CEq.proof_sr_sound_std_order {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (j.judg b)) :
    j.HoldsRuns (poolEqRuns 𝔸) := by
  have h' := CDerOn.proof_sr_soundOrder_std hDS hDF hLaw hDet hU hRoT h
  cases j with
  | reg L r r' P => exact h'
  | lab L t t' M => exact h'

end
end SC.Std

end SSA.Designated
