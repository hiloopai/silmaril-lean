module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Check.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Correctness

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission

/-- Admission validates the table reconstructed from the slice; it does
not replace it or override entries with the sidecar readouts. -/
theorem table_of_check {s : Slice} {e : Enumerator.Capture} {it : Enumerator.Iteration}
    {i : Inputs} {t : Table} (ok : check s e it i = some t) : certifiedTable s = some t :=
  admissionTable s e it i t ok

/-- The admitted table supplies all the selected semantic premises at once;
its graph and return readouts agree with the same interpretation. -/
theorem sound (s : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration) (i : Inputs)
    (t : Table) (h : check s e it i = some t) :
    premises t.valuation i ∧ agreesGraph t i.graph = true ∧ ReturnJoin.checkReadouts t.valuation i.ret = true :=
  admissionSound s e it i t h

variable {d : Dependencies.Capture} {m : MemoryAssertions.Capture} {tc : TypedBranch.Capture}
  {o : Observations} {first : Nat} {u : Upstream} {es : List Emission} {k : Certificate tc o first u es}

/-- Compose the typed source links with the admitted solver slice to recover
both exact RF sources and the original return expression. Raw execution and
exhaustive enumeration are not consequences of this theorem. -/
theorem sourceAndReturn (a : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration)
    (i : Inputs) (t : Table) (ok : check a e it i = some t) {s : Dependencies.StaticActivity k d i.guard}
    {l : ExactRf.Linked s m i.rf} (ln : CatSource.Linked l i.cat) (rf : ExactRf.Semantics.Attributed l)
    (ptr : PointerSupport.Semantics.Attributed s m i.location i.pointer)
    (write : WritePayload.Semantics.Attributed k.shape m i.pointer i.write)
    (target : TargetBounds.Linked s m i.bounds) (compare : k.shape.body.compare = 17)
    (core : ReturnJoin.Core i.ret) :
    CatSource.Semantics.Selected t.valuation ∧
      ReturnJoin.eval t.valuation i.ret i.ret.original = some (.loadedInt (.specified 23)) :=
  checkedSourceAndReturn a e it i t ok ln rf ptr write target compare core

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission
