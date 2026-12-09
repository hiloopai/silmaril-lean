module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BinaryPowers.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.BinaryPowers

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BinaryPowers

/-- Extend a single certified interpretation by the exact installed binary
power roots, preserving all previously certified values. -/
theorem joint {a : Algebra} {src : Inputs} {p : CommonWindow.Prior}
    {en : Enumerator.Capture} {it : Enumerator.Iteration} (previous : BindSupport.Holds a src p en it)
    (inventory : indexed src p en it = true) (ok : check (apply a) en it = true) :
    Holds (apply a) src p en it := certify previous inventory ok

/-- Filling undefined applications cannot alter this certified cut. -/
theorem preserve_fallback {a : Algebra} {src : Inputs} {p : CommonWindow.Prior}
    {en : Enumerator.Capture} {it : Enumerator.Iteration} (fallback : Algebra)
    (h : Holds a src p en it) : Holds (merge a fallback) src p en it := preserve fallback h

/-- A previous successful exact DAG evaluation survives a fallback. -/
theorem eval_preserve_fallback (a fallback : Algebra) (c : MemoryAssertions.Capture)
    (fuel term : Nat) (v : ExactRf.Semantics.Value)
    (h : ExactRf.Semantics.evalWith a c fuel term = some v) :
    ExactRf.Semantics.evalWith (merge a fallback) c fuel term = some v := evalKeep a fallback c fuel term v h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BinaryPowers
