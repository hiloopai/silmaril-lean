module

public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruAll.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Std.SoundRunsOrderLaws.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Std.FlipAx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/DetConv.lean
   Revision b0560279ae0041ad8f793478473b08c933f2d774. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vb0560279.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The standard SC heap satisfies (C) by the locality-based induction. -/
theorem detConv_std : Pool.DetConv (model 𝔸).Mt (thr 𝔸).sem :=
  Pool.detConv Heap.w1 mt_equivariant mt_noInvent
    (fun a => Model.mt_localAct SSA.Std.localActD16 Heap.w1 a) (Model.mt_not_blocked not_blocked)
    (thr 𝔸).sem_smul

/-- The standard choice rule needs no determinacy premise from the caller. -/
theorem detSoundOrder : V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸) :=
  V4b3f8f5b.SC.Std.detSoundOrder_std detConv_std

section Sound

variable {R : Bool → CRuleD16 → Prop}
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
  (hRoT : ∀ b, R b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)
include hU hRoT

/-- Standard judgments are sound with the uniformity and total read-only rule guards. -/
theorem CDerOn.soundOrder_std_det {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    V4b3f8f5b.Ref.CJudg.SemOrder (fun _ => poolEqRuns 𝔸) j :=
  V4b3f8f5b.SC.Std.CDerOn.soundOrder_std_laws_ofConv detConv_std hU hRoT h

/-- At either flag a derived equation holds for standard run equality under the same guards. -/
theorem CEq.sound_std_order_det {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (j.judg b)) :
    j.HoldsRuns (poolEqRuns 𝔸) :=
  V4b3f8f5b.SC.Std.CEq.sound_std_order_laws_ofConv detConv_std hU hRoT h

end Sound

/-- At every heap with empty tokens the flip is valid and fails inductive determinacy. -/
theorem flip_not_detR (D : Finset 𝔸) (h : Heap 𝔸) :
    SSA.Pool.ValidRuns (model 𝔸).Mt (thr 𝔸).sem (fun _ => Set.univ) (fun _ => ∅) D
        (Tree.thrF (Tree.op (flipS 𝔸).ch)) ((h, emp) : Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∧
      ¬ Pool.DetR (model 𝔸).Mt (thr 𝔸).sem D (Tree.thrF (Tree.op (flipS 𝔸).ch))
        ((h, emp) : Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml) :=
  ⟨Machine.Sched.validRuns_flip (flipS 𝔸) D _, Machine.Sched.not_detR (flipS 𝔸) Heap.w1
    mt_equivariant mt_noInvent (Model.mt_localAct SSA.Std.localActD16 Heap.w1)
    (Model.mt_not_blocked not_blocked) (thr 𝔸).sem_smul (V54a6cc9d.SC.Pool.hasStart_emp _ _ _ D h)⟩

end SSA.Vb0560279.SC.Std
