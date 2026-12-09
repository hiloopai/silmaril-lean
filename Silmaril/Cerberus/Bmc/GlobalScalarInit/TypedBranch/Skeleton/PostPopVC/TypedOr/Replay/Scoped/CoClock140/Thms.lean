module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock140.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.CoClock

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock140

open Silmaril.Logic.Smt (SE)

/-- Strict `a < b` is the negation of `b - a ≤ 0` for the same typed co-clocks. -/
theorem strict_iff (m : Model) (a b : SE) :
    Replay.eval m (clockCmp "lt" (coClockTerm a) (coClockTerm b)) ↔ ¬ Replay.eval m (coClockDiffLE b a) :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.CoClock.strict_iff m a b

theorem rewrite146 {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar) : Replay.Holds r.terms m 8018 :=
  validate_row h site.row146 (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)

/-- Node 140 uses only the installed modification-order equation at
slot 1002. No arithmetic fact or local tester is added as an assumption. -/
theorem sound {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar)
    (inputs : InputsOn r.packet m support) : Replay.Holds r.terms m 8026 :=
  validate_row h site.clause (fun _ bad => nomatch bad) inputs

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock140
