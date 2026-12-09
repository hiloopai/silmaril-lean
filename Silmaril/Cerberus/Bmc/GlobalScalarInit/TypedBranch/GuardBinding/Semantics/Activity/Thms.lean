module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Activity.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Activity.Correctness

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Activity

open Silmaril.Logic.Smt

/-- The indices enumerate exactly the typed carrier, not just its active
subset. The skeleton certificate pairs that carrier with the upstream rows. -/
theorem typedCarrier (s : Branch.Shape) :
    List.ofFn (fun i : Fin Branch.Rows => typedId s (Branch.Row.ofIndex i)) =
      Branch.carrier s.global s.body := rfl

variable {c : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Skeleton.Emission}

/-- On the matched raw trees, arm activity reads exactly the named Boolean
in the guard valuation; all other rows are active. -/
theorem observedDecision {k : Skeleton.Certificate c o first u es} {g : Capture}
    (rows : Matches k g) (named : g.positive = Decision.bv Decision.condition)
    (v : Valuation) (i : Fin Branch.Rows) :
    observed k v i = some (.bool (match Branch.Row.ofIndex i with
      | .yes => v.bool (Decision.wireName Decision.condition)
      | .no => !(v.bool (Decision.wireName Decision.condition))
      | _ => true)) :=
  observedDecisionProof rows named v i

/-- Under the specified admitted read and the queued decision/support and
target bounds, all six actual guard trees evaluate to the Lean activity mask
under the certified ID map. Neither the result read nor memory consistency is
required to evaluate these trees. -/
theorem agrees {k : Skeleton.Certificate c o first u es} {g : Capture} (l : Linked k g)
    (rows : Matches k g) (m : Decision.Matches g k.shape.body.compare l.guardLoad)
    (v : Valuation) (h : Holds v g) (reads : Branch.ReadValues) (thread : Preexec.ThreadId)
    (bounds : Decision.Bounds v k.shape.global.observed.lo k.shape.global.observed.hi)
    (low : k.shape.global.observed.lo ≤ 0) (high : 1 ≤ k.shape.global.observed.hi)
    (hz : Branch.signed k.shape.global reads.guard)
    (load : observe v l.guardLoad = some (.loaded (.specified reads.guard))) (i : Fin Branch.Rows) :
    observed k v i = some (.bool ((k.shape.fixed thread reads).active i)) :=
  agreesProof l rows m v h reads thread bounds low high hz load i

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Activity
