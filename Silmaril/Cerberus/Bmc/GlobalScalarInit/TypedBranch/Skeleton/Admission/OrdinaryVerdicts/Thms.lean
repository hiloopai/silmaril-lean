module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts

/-- A checked ranking certificate rules out cycles without requiring clocks on
isolated vertices. This conclusion is about the ranked matrix, not SMT extension. -/
theorem noCycle_of_checkRank {m : Cat.Matrix Branch.Rows} {rank : V → Option Int}
    (ok : checkRank m rank = true) (a : V) : ¬ Relation.TransGen m.Holds a a :=
  Silmaril.BmcOrdinaryVerdictProofs.checkedRank ok a

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate tc o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {sa : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {rf : ExactRf.Capture}

theorem values_of_check (l : ExactRf.Linked sa m rf) (c : CatSource.Capture) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (s : Slice) (i : Inputs) (t : Table) (r : HbProjection.Readouts)
    (v : Readouts) (q : CohProjection.Comparison) (built : CohProjection.prepare (catView c) i.graph t r = some q)
    (ok : check l c en it s i t r v = true) : checkValues (catView c) t r q v = true :=
  Silmaril.BmcOrdinaryVerdictProofs.valuesOfCheck l c en it s i t r v q built ok

/-- Acyclicity of the joined installed `sb | rf` operands, before transport to
an independently reconstructed source candidate. -/
theorem installedNoThinAir (l : ExactRf.Linked sa m rf) (c : CatSource.Capture) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (s : Slice) (i : Inputs) (t : Table) (r : HbProjection.Readouts)
    (v : Readouts) (q : CohProjection.Comparison) (built : CohProjection.prepare (catView c) i.graph t r = some q)
    (ok : check l c en it s i t r v = true) (a : V) : ¬ Relation.TransGen (sbRf r q).Holds a a :=
  noCycle_of_checkRank (Silmaril.BmcOrdinaryVerdictProofs.checkedValuesRank
    (Silmaril.BmcOrdinaryVerdictProofs.valuesOfCheck l c en it s i t r v q built ok)) a

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts
