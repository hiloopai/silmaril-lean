module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision.Correctness

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision

open Silmaril.Logic.Smt

/-- Every valuation of the exact queued slice with the specified in-range
read gives the signed comparison, independently of the choice variables,
out-of-range conversion arms and the accessor value on unspecified data. -/
theorem decisionValue {g : Capture} {cmp : Int} {read : SE} (m : Matches g cmp read)
    (v : Valuation) (h : Holds v g) {lo hi z : Int}
    (bounds : Bounds v lo hi) (low : lo ≤ 0) (high : 1 ≤ hi)
    (hz : InRange lo hi z) (hc : InRange lo hi cmp)
    (load : observe v read = some (.loaded (.specified z))) :
    observe v g.positive = some (.bool (decide (z = cmp))) :=
  decisionValueProof m v h bounds low high hz hc load

variable {c : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Skeleton.Emission}

/-- Use the read and compare literal from the certified typed/skeleton link.
Only the target's `ivmin`/`ivmax` bindings and the specified loaded value are
external to the captured queued terms. The signed range must contain 0 and 1. -/
theorem linkedDecisionValue {k : Skeleton.Certificate c o first u es} {g : Capture} (l : Linked k g)
    (m : Matches g k.shape.body.compare l.guardLoad) (v : Valuation) (h : Holds v g) {z : Int}
    (bounds : Bounds v k.shape.global.observed.lo k.shape.global.observed.hi)
    (low : k.shape.global.observed.lo ≤ 0) (high : 1 ≤ k.shape.global.observed.hi)
    (hz : Branch.signed k.shape.global z) (load : observe v l.guardLoad = some (.loaded (.specified z))) :
    observe v g.positive = some (.bool (decide (z = k.shape.body.compare))) :=
  decisionValue m v h bounds low high hz k.shape.admitted.2.2.2.1 load

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision
