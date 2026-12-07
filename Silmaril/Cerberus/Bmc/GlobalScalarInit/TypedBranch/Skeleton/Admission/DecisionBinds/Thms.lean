module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.DecisionBinds.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.DecisionBinds
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.StoreBinds.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.DecisionBinds

/-- Add the three installed decision roots to the store and return result
without extending or modifying the return-prefix valuation again. -/
theorem joint_of_selected {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
    {u : Skeleton.Upstream} {es : List Skeleton.Emission} {k : Skeleton.Certificate tc o first u es}
    {guard : GuardBinding.Capture} (linked : GuardBinding.Linked k guard)
    {m : MemoryAssertions.Capture} {p : PointerSupport.Capture}
    {c : WritePayload.Capture} (source : WritePayload.Linked k.shape m p c)
    (v : ReturnJoin.Valuation) (s : Slice) (r : ReturnJoin.Slice) (e : Enumerator.Capture)
    (it : Enumerator.Iteration) (g : Projected.Execution) (a : ReturnJoin.Prefix.Arithmetic)
    (selected : CatSource.Semantics.Selected v) (prefixOk : ReturnJoin.Prefix.check v r e it g 23 a = true)
    (storeOk : StoreBinds.check (ReturnJoin.Prefix.extend v 23 a) s e it c = true)
    (decisionOk : check (ReturnJoin.Prefix.extend v 23 a) s e it guard = true) :
    let w := ReturnJoin.Prefix.extend v 23 a
    GuardBinding.selectedBranch tc guard.branchPath = true ∧ Holds w s e it guard ∧
      StoreBinds.Holds w s e it c ∧ (∀ q ∈ r.slots, ReturnJoin.eval w r q.installed = some (.bool true)) ∧
      ReturnJoin.eval w r r.original = some (.loadedInt (.specified 23)) :=
  ⟨linked.typedPath, replay decisionOk, (StoreBinds.joint_of_selected source v s r e it g a selected prefixOk storeOk).2⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.DecisionBinds
