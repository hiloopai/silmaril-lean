module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Aggregate.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Aggregate

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Aggregate

/-- Under the four local semantic laws, the tracked query checks the restored
queue and the negation of the ordered positive VC aggregate, with the tracker
active. This is an equality in a single valuation, not a solver theorem. -/
theorem tracked_eq (c : Capture) (v : Valuation) (ok : check c = true) (laws : Laws c v) :
    tracked c v = (v c.tracker && (restored c v && !(positiveItems c).all v)) :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Aggregate.tracked_eq c v ok laws

/-- For an authenticated restored valuation with an active tracker, the
query accepts exactly when some body or memory aggregate input is false. -/
theorem tracked_iff_false_item (c : Capture) (v : Valuation) (ok : check c = true)
    (laws : Laws c v) (base : restored c v = true) (active : v c.tracker = true) :
    tracked c v = true ↔ ∃ r ∈ positiveItems c, v r = false :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Aggregate.tracked_iff_false_item
    c v ok laws base active

/-- Discharge positive items proved true in this same valuation. Any false
item witnessed by the tracked query must lie outside `known`. -/
theorem tracked_iff_remaining_false (c : Capture) (v : Valuation) (ok : check c = true)
    (laws : Laws c v) (base : restored c v = true) (active : v c.tracker = true)
    (known : List Nat) (valid : ∀ r ∈ known, v r = true) :
    tracked c v = true ↔ ∃ r ∈ positiveItems c, r ∉ known ∧ v r = false :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Aggregate.tracked_iff_remaining_false
    c v ok laws base active known valid

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Aggregate
