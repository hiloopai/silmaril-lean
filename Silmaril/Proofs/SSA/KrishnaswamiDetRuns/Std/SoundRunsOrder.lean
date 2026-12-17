module

public import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EqPoolRunsLaw.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Std.SoundOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundRunsOrder.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4b3f8f5b.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {R : Bool → CRuleD16 → Prop}
  (hLaw : ∀ b, R b .law → EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b)
  (hDet : ∀ b, R b .det → EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
  (hRoT : ∀ b, R b .roInv → Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)

include hLaw hDet hU hRoT

theorem CDerOn.proof_soundOrder_std {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    Ref.CJudg.SemOrder (fun _ => poolEqRuns 𝔸) j :=
  Ref.CDerOn.sem_pool_order SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    not_blocked hLaw hDet hU hRoT h

theorem CEq.proof_sound_std_order {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (j.judg b)) :
    j.HoldsRuns (poolEqRuns 𝔸) := by
  have h' := CDerOn.proof_soundOrder_std hLaw hDet hU hRoT h
  cases j with
  | reg L r r' P => exact h'
  | lab L t t' M => exact h'

end

end SSA.V4b3f8f5b.SC.Std
