module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock68.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.CoClock68

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock68

open Silmaril.Logic.Smt (SE)

theorem eval_comparison (m : Model) (a b : SE) :
    Replay.eval m (compareTerm a b) ↔ m.coClock (eventDenote m a) - m.coClock (eventDenote m b) ≤ 0 :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.CoClock68.eval_comparison m a b

theorem ctor01 (m : Model) : eventDenote m (eventCtor "0") = 0 ∧ eventDenote m (eventCtor "1") = 1 :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.CoClock68.ctor01 m

/-- The shared atom of 68 and 71 is interpreted as a signed integer
comparison of the co-clock difference, in native operand order. -/
theorem comparison {r : Result} {wire sidecar : ByteArray} (site : Linked r wire sidecar) (m : Model) :
    Replay.Holds r.terms m 8001 ↔ m.coClock 1 - m.coClock 0 ≤ 0 := by
  rw [Replay.Holds, site.exactComparison]
  simp only [Option.some.injEq, exists_eq_left', eval_comparison, (ctor01 m).1, (ctor01 m).2]

/-- The two native definitional axioms are checked without assumptions
or asserted support. They do not assert the truth of the comparison. -/
theorem clauses {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar) :
    Replay.Holds r.terms m 8006 ∧ Replay.Holds r.terms m 8008 :=
  ⟨validate_row h site.row68 (fun _ bad => nomatch bad) (fun _ bad => nomatch bad),
   validate_row h site.row71 (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock68
