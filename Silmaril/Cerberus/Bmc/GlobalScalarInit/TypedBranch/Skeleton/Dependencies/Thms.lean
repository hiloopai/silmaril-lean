module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Dependencies.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Activity.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Dependencies

open GuardBinding Semantics

variable {c : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}

/-- The joint certificate gives all six bits under the same conditional
valuation contract as `Activity.agrees`. Static checking adds no model facts. -/
theorem StaticActivity.agrees {k : Certificate c o first u es} {d : Capture} {g : GuardBinding.Capture}
    (s : StaticActivity k d g) (v : Valuation) (h : Holds v g) (reads : Branch.ReadValues)
    (thread : Preexec.ThreadId) (bounds : Decision.Bounds v k.shape.global.observed.lo k.shape.global.observed.hi)
    (low : k.shape.global.observed.lo ≤ 0) (high : 1 ≤ k.shape.global.observed.hi)
    (hz : Branch.signed k.shape.global reads.guard)
    (load : observe v s.link.guardLoad = some (.loaded (.specified reads.guard))) (i : Fin Branch.Rows) :
    Activity.observed k v i = some (.bool ((k.shape.fixed thread reads).active i)) :=
  Activity.agrees s.link s.activity s.decision v h reads thread bounds low high hz load i

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Dependencies
