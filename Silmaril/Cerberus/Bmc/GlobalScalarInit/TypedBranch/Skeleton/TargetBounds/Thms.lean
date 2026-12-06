module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Dependencies.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds.Correctness

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds

open GuardBinding Semantics

variable {t : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {b : Capture}

/-- Satisfaction of the exact two installed equations forces the checked
signed-int range for this target, including the range of `0` and `1`. -/
theorem Linked.forces (l : Linked s m b) (v : Valuation) (sat : Holds b v) :
    Decision.Bounds v k.shape.global.observed.lo k.shape.global.observed.hi ∧
      k.shape.global.observed.lo ≤ 0 ∧ 1 ≤ k.shape.global.observed.hi :=
  forcesProof l v sat

/-- Use the actual setup terms instead of assuming the valuation's bounds.
The admitted specified primitive read still must be supplied. -/
theorem Linked.agrees (l : Linked s m b) (v : Valuation) (setup : Holds b v)
    (bind : Semantics.Holds v g) (reads : Branch.ReadValues) (thread : Preexec.ThreadId)
    (hz : Branch.signed k.shape.global reads.guard)
    (load : observe v s.link.guardLoad = some (.loaded (.specified reads.guard))) (i : Fin Branch.Rows) :
    Activity.observed k v i = some (.bool ((k.shape.fixed thread reads).active i)) :=
  let h := l.forces v setup
  s.agrees v bind reads thread h.1 h.2.1 h.2.2 hz load i

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds
