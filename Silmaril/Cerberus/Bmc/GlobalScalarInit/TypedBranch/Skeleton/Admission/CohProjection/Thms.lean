module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.HbProjection.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection

open Cat (Matrix)

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate tc o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {sa : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {rf : ExactRf.Capture}

/-- On active pairs, the model bits agree with the resolved pinned source
bindings in the environment built from this receipt. -/
theorem cells_of_check (l : ExactRf.Linked sa m rf) (c : CatSource.Capture) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (s : Slice) (i : Inputs) (t : Table) (r : HbProjection.Readouts)
    (q : Comparison) (built : prepare c i.graph t r = some q) (ok : check l c en it s i t r = true)
    (a b : V) (ha : q.env.active a = true) (hb : q.env.active b = true) :
    q.hb a b = q.sourceHb a b ∧ q.eco a b = q.sourceEco a b :=
  cellsProof q (factsProof l c en it s i t r q built ok).2 a b ha hb

/-- The accepted installed HB layer retains the ranked positive closure
certificate, on the same checkpoint as the ECO layer. -/
theorem closure_of_check (l : ExactRf.Linked sa m rf) (c : CatSource.Capture) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (s : Slice) (i : Inputs) (t : Table) (r : HbProjection.Readouts)
    (q : Comparison) (built : prepare c i.graph t r = some q) (ok : check l c en it s i t r = true)
    (a b : V) (ha : r.active a = true) (hb : r.active b = true) :
    r.hb.Holds a b ↔ (r.step.guard r.active).plus.Holds a b :=
  HbProjection.closure_of_check l _ _ it s i t r id
    (factsProof l c en it s i t r q built ok).1 a b ha hb

/-- The six installed diagonals imply the pinned source coherence judgement
on the environment constructed from the observed primitives. -/
theorem coherence_of_check (l : ExactRf.Linked sa m rf) (c : CatSource.Capture) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (s : Slice) (i : Inputs) (t : Table) (r : HbProjection.Readouts)
    (q : Comparison) (built : prepare c i.graph t r = some q) (ok : check l c en it s i t r = true)
    (a : V) : ¬ (Cat.RC11.coherence q.env).Holds a a :=
  coherenceProof c i.graph t r q built (factsProof l c en it s i t r q built ok).2 a

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection
