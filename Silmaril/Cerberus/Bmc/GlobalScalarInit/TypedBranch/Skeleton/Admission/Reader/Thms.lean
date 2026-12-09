module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Reader.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.AdmittedReader

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream}
  {es : List Emission} {k : Certificate tc o first u es} {d : Dependencies.Capture}
  {i : Inputs} {s : Dependencies.StaticActivity k d i.guard} {m : MemoryAssertions.Capture}

/-- For the installed reader, checked structural attachments, projection and
admission give the two projected load values, selected arm and original
return together. This does not construct the input captures, emitter output,
or a satisfying solver assignment. -/
theorem ReaderLinks.result (l : ReaderLinks s m) {a : Slice} {e : Enumerator.Capture}
    {it : Enumerator.Iteration} {t : Table} (ok : check a e it i = some t)
    {p : Projected.Capture} {sk : Branch.SkeletonV1.Capture}
    (projection : Projected.check p e i.cat d sk = true)
    (pair : (i.graph,it) ∈ p.executions.zip e.iterations) : ReaderResult l t :=
  readerProof l ok projection pair

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission
