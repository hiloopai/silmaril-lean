module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.ReadBinding.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected

open ExactRf.Semantics
open GuardBinding.Semantics.Decision (lv Bounds InRange)

/-- Pointwise premises for the pinned branch motif: the actual queued
conversion/comparison bindings and the three relevant Common assertions.
Initial allocation, RF choice, and production of the valuation are separate. -/
structure GuardPremises (c : ExactRf.Capture) (g : GuardBinding.Capture)
    (v : Valuation) (lo hi cmp z : Int) : Prop where
  scope : GuardBinding.Semantics.Decision.Matches g cmp (lv (readValueName 0))
  queued : GuardBinding.Semantics.Holds v.guard g
  bounds : Bounds v.guard lo hi
  low : lo ≤ 0
  high : 1 ≤ hi
  compared : InRange lo hi cmp
  inRange : InRange lo hi z
  specified : primitive v 0 = .specified z
  valueShape : checkTerm c "rval" (readEvent 0) (valueClause 0) = true
  valueSat : evalTerm v c "rval" (readEvent 0) = some (.bool true)
  yesShape : checkTerm c "guard" 3 (guardClause 3) = true
  yesSat : evalTerm v c "guard" 3 = some (.bool true)
  noShape : checkTerm c "guard" 4 (guardClause 4) = true
  noSat : evalTerm v c "guard" 4 = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected
