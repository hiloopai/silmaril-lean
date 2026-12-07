module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Defs

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.CoClock

open Silmaril.Logic.Smt (SE)
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay

theorem difference_le (m : Model) (a b : SE) :
    eval m (coClockDiffLE a b) ↔ m.coClock (eventDenote m a) - m.coClock (eventDenote m b) ≤ 0 := by
  simp [coClockDiffLE, clockCmp, clockCmpKey, boolSort, intSort, eval, clockOperand,
    intBinTerm, intBinKey, coClockTerm, coClockKey, intLitTerm, coClockDiffOperands,
    coClockNegOperand, coClockOperand, intDenote, eventSort, eventKey]

theorem strict_iff (m : Model) (a b : SE) :
    eval m (clockCmp "lt" (coClockTerm a) (coClockTerm b)) ↔ ¬ eval m (coClockDiffLE b a) := by
  rw [difference_le]
  have direct : eval m (clockCmp "lt" (coClockTerm a) (coClockTerm b)) ↔
      m.coClock (eventDenote m a) < m.coClock (eventDenote m b) := by
    simp [clockCmp,clockCmpKey,coClockTerm,coClockKey,boolSort,intSort,eval,clockOperand,coClockOperand]
  rw [direct]
  omega

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.CoClock
