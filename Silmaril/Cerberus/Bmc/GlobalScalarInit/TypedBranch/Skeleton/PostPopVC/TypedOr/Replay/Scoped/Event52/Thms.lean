module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event52.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Event52

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event52

/-- The finite-premise site is the RF-inverse result on Event 2 in the
shared interpretation, not a bound on an unrelated model field. -/
theorem range_iff (m : Model) : InRange m ↔ m.rfInv 2 < 6 :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Event52.range_iff m

/-- Native constructor-reflection leaves for the three open exclusions.
Unlike the frontier itself, these are accepted context-free replay rows. -/
theorem reflection_leaves {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar) :
    Replay.Holds r.terms m 7603 ∧ Replay.Holds r.terms m 7606 ∧ Replay.Holds r.terms m 7609 :=
  ⟨validate_row h site.leaf0 (fun _ bad => nomatch bad) (fun _ bad => nomatch bad),
   validate_row h site.leaf2 (fun _ bad => nomatch bad) (fun _ bad => nomatch bad),
   validate_row h site.leaf5 (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)⟩

/-- The native 53 shape is contradictory under the finite premise, the
three checked local formulas and the three explicitly open predecessors. -/
theorem conflict_of_frontier {r : Result} {m : Model} {wire sidecar : ByteArray}
    (site : Linked r wire sidecar) (range : InRange m) (frontier : FrontierHolds r.terms m)
    (assumptions : locals.Holds r.terms m) : Replay.Holds r.terms m 114 :=
  ⟨_,site.bottom,Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Event52.conflict_of_frontier
    site range frontier assumptions⟩

/-- Discharges the three exact locals from the conditional conflict. The
range and frontier conditions remain premises; this is not accepted row 52. -/
theorem clause_of_frontier {r : Result} {m : Model} {wire sidecar : ByteArray}
    (site : Linked r wire sidecar) (range : InRange m) (frontier : FrontierHolds r.terms m) :
    Replay.Holds r.terms m 7614 :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Event52.clause_of_frontier site range frontier

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event52
