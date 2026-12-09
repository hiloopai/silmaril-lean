module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.OrderWindow.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrderWindow

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.OrderWindow

open OrdinaryVerdicts.Reverse

/-- Extend the covered ordinal set without changing the interpretation.
The typed clock, primitive, HB export and ECO proofs use the same `x`. -/
theorem joint (w : ReturnJoin.Valuation) (x : Extension) (s : Slices) (index : indexed s = true)
    (clock : ClockJoint.Holds s.clock x) (primitive : PrimitiveOrder.Attached s.primitive x)
    (exportHb : HbExport.Attached s.exportHb x) (eco : Eco.Attached s.eco x) :
    ((roots s).map JointWindow.Root.ordinal).Perm ordinals ∧ Holds s (apply w x) :=
  joined w x s index clock primitive exportHb eco

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.OrderWindow
