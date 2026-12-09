module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Transport.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdictTransport

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts

open Cat

variable {tc : TypedBranch.Capture} {obs : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate tc obs first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {sa : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {rf : ExactRf.Capture}

/-- All five ordinary RC11 source judgements on an independently supplied
candidate under checked installed roots and explicit active support agreement.
No claim about flags/UB, base admission of the local candidate, receipt trust,
or extending a source candidate to an SMT model. -/
theorem local_ordinary_of_check {n : Nat} (l : ExactRf.Linked sa m rf) (c : CatSource.Capture)
    (en : Enumerator.Capture) (it : Enumerator.Iteration) (s : Slice) (i : Inputs) (t : Table)
    (r : HbProjection.Readouts) (v : Readouts) (q : CohProjection.Comparison)
    (built : CohProjection.prepare (catView c) i.graph t r = some q)
    (ok : check l c en it s i t r v = true) (o : Operands) (read : operands (catView c) t = some o)
    (binds : bindingCheck o r q.env = true) (e : V ≃ Fin n) (η : Env n)
    (agree : RC11.CoherenceSupport e q.env η) (empty : emptyScFence η = true) : RC11.OrdinaryChecks η :=
  transportOrdinary l c en it s i t r v q built ok o read binds e η agree empty

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts
