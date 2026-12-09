module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.StoreBinds.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.StoreBinds
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Prefix.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.StoreBinds

/-- The typed write payload slice and the return prefix both hold in the
same extension. No additional store, guard or pointer assignment is installed. -/
theorem joint_of_selected {shape : Branch.Shape} {m : MemoryAssertions.Capture} {p : PointerSupport.Capture}
    {c : WritePayload.Capture} (source : WritePayload.Linked shape m p c)
    (v : ReturnJoin.Valuation) (s : Slice) (r : ReturnJoin.Slice) (e : Enumerator.Capture)
    (it : Enumerator.Iteration) (g : Projected.Execution) (a : ReturnJoin.Prefix.Arithmetic)
    (selected : CatSource.Semantics.Selected v) (prefixOk : ReturnJoin.Prefix.check v r e it g 23 a = true)
    (storeOk : check (ReturnJoin.Prefix.extend v 23 a) s e it c = true) :
    let w := ReturnJoin.Prefix.extend v 23 a
    WritePayload.checked shape m p.ast c = true ∧ Holds w s e it c ∧
      (∀ q ∈ r.slots, ReturnJoin.eval w r q.installed = some (.bool true)) ∧
      ReturnJoin.eval w r r.original = some (.loadedInt (.specified 23)) :=
  let h := ReturnJoin.Prefix.of_selected v r e it g a selected prefixOk
  ⟨source.valid, replay storeOk, h.2.1, h.2.2.2⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.StoreBinds
