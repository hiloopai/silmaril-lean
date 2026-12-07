module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.OrderWindow.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.JointWindow.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.OrderWindow

open OrdinaryVerdicts OrdinaryVerdicts.Reverse
open ExactRf.Semantics (evalWith)

private theorem familyHolds (s : Slices) (x : Extension)
    (clock : ClockJoint.Holds s.clock x) (primitive : PrimitiveOrder.Attached s.primitive x)
    (exportHb : HbExport.Attached s.exportHb x) (eco : Eco.Attached s.eco x)
    (family : ClockJoint.Slice × List CatSource.Entry) (mem : family ∈ families s) :
    ∀ e ∈ family.2, evalWith (algebra x) family.1.cat.rf.ast 56 e.term = some (.bool true) := by
  simp only [families, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h <;> subst family
  · exact clock.ordinary
  · exact clock.hb
  · exact clock.fr
  · exact clock.mo
  · intro r hr
    have key := (List.mem_filter.mp hr).2
    simp [PscDependencies.families] at key
    exact key.elim (clock.scb r hr) (clock.sbOther r hr)
  · exact clock.fence
  · exact clock.common
  · exact primitive.holds
  · exact exportHb.exported
  · exact eco.eco

theorem joined (w : ReturnJoin.Valuation) (x : Extension) (s : Slices) (index : indexed s = true)
    (clock : ClockJoint.Holds s.clock x) (primitive : PrimitiveOrder.Attached s.primitive x)
    (exportHb : HbExport.Attached s.exportHb x) (eco : Eco.Attached s.eco x) :
    ((roots s).map JointWindow.Root.ordinal).Perm ordinals ∧ Holds s (apply w x) := by
  refine ⟨List.isPerm_iff.mp index, ?_⟩
  intro r hr
  obtain ⟨family, hf, h⟩ := List.mem_flatMap.mp hr
  have truth := JointWindow.collect_holds family.1 family.2 x (familyHolds s x clock primitive exportHb eco family hf) r h
  exact cat_preserved w x truth

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.OrderWindow
