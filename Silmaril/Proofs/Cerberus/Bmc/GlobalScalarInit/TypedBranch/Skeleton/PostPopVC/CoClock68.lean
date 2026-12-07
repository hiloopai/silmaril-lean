module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock68.Defs
import all Init.Data.Nat.ToString

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.CoClock68

open Silmaril.Logic.Smt (SE)
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay

theorem eval_comparison (m : Model) (a b : SE) :
    eval m (Scoped.CoClock68.compareTerm a b) ↔
      m.coClock (eventDenote m a) - m.coClock (eventDenote m b) ≤ 0 := by
  simp [Scoped.CoClock68.compareTerm, clockCmp, clockCmpKey, boolSort, intSort, eval, clockOperand,
    intBinTerm, intBinKey, coClockTerm, coClockKey, intLitTerm, coClockDiffOperands,
    coClockNegOperand, coClockOperand, intDenote, eventSort, eventKey]

theorem ctor01 (m : Model) : eventDenote m (eventCtor "0") = 0 ∧
    eventDenote m (eventCtor "1") = 1 := by
  have z : "0".toNat? = some 0 := by
    rw [String.toNat?_eq_some_ofDigitChars (by rw [String.isNat_iff]; decide +kernel)]
    decide +kernel
  have o : "1".toNat? = some 1 := by
    rw [String.toNat?_eq_some_ofDigitChars (by rw [String.isNat_iff]; decide +kernel)]
    decide +kernel
  simp [eventCtor,eventDenote,eventSort,eventKey,z,o]

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.CoClock68
