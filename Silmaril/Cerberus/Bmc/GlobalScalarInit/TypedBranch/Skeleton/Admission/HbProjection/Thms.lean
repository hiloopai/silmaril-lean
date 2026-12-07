module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.HbProjection.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.HbProjection

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.HbProjection

open Cat (Matrix)

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate tc o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {rf : ExactRf.Capture}

/-- On active pairs, the checked CAT `hb` readouts are the positive closure
of the checked installed step readouts. This says nothing about `eco`. -/
theorem closure_of_check (l : ExactRf.Linked s m rf) (c : CatSource.Capture) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (slice : Slice) (inputs : Inputs) (t : Table)
    (r : Readouts) (rank : Fin Branch.Rows → Fin Branch.Rows)
    (ok : check l c en it slice inputs t r rank = true)
    (a b : Fin Branch.Rows) (ha : r.active a = true) (hb : r.active b = true) :
    r.hb.Holds a b ↔ (r.step.guard r.active).plus.Holds a b :=
  let h := checkFacts l c en it slice inputs t r rank ok
  closureProof r rank h.1 h.2 a b ha hb

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.HbProjection
