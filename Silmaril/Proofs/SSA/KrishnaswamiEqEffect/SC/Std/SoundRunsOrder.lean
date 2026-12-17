module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.SoundOrder.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.SoundRunsOrder.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/SoundRunsOrder.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Vff77e904.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {R : Bool → CRuleD16 → Prop}
  (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.SatOrder (poolEqRuns 𝔸) (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) b)
  (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)

include hLaw hDet hU

theorem CDerOn.proof_sound_std_ofLaws {j : CJudg (thr 𝔸) (Vff77e904.SC.Std.eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R j) : j.Sem fun _ => poolEqRuns 𝔸 :=
  Ref.CDerOn.sem_pool SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
    not_blocked hLaw hDet hU h

theorem CEq.proof_sound_std_ofLaws {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (Ref.CEqJ.judg b j)) : j.HoldsRuns (poolEqRuns 𝔸) := by
  have h' := CDerOn.proof_sound_std_ofLaws hLaw hDet hU h
  cases j with
  | reg L r r' P => exact h'
  | lab L t t' M => exact h'

end

end SC.Std

end SSA.Va743ddf4
