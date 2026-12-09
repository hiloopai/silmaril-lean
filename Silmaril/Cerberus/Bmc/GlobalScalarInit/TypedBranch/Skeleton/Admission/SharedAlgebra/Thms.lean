module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra

open ExactRf.Semantics (Value evalWith)

theorem transport {f g : Algebra} {a : MemoryAssertions.Capture} {fuel term : Nat} {v : Value}
    (ok : compatible f g a fuel term = true) (value : evalWith f a fuel term = some v) :
    evalWith g a fuel term = some v := compatibleTransport f g a fuel term ok v value

/-- Filling missing CAT applications cannot change a successful CAT denotation. -/
theorem cat_preserved (w : ReturnJoin.Valuation) (x : OrdinaryVerdicts.Reverse.Extension)
    {a : MemoryAssertions.Capture} {fuel term : Nat} {v : Value}
    (h : evalWith (OrdinaryVerdicts.Reverse.algebra x) a fuel term = some v) :
    evalWith (apply w x) a fuel term = some v :=
  evalPreserved _ _ (fun _ _ _ _ _ part => by simp [apply, merge, part]) a fuel term v h

open OrdinaryVerdicts.Reverse in
/-- Transport the previously attached assertions into one algebra and keep
all source CAT denotations. No equality of receipt-local references is used. -/
theorem joint (w : ReturnJoin.Valuation) (x : Extension) (s : Slice) (r : ReturnJoin.Slice)
    (en : Enumerator.Capture) (it : Enumerator.Iteration) (g : GuardBinding.Capture) (payload : WritePayload.Capture)
    (tid race release : ClockJoint.Slice) (ok : checkScalar w x s r = true)
    (decisions : DecisionBinds.Holds w s en it g) (stores : StoreBinds.Holds w s en it payload)
    (prefixRoots : ∀ q ∈ r.slots, ReturnJoin.eval w r q.installed = some (.bool true))
    (returned : ReturnJoin.eval w r r.original = some (.loadedInt (.specified 23)))
    (cat : JointWindow.Holds tid race release x) : Holds (apply w x) s r en it g payload tid race release :=
  jointHolds w x s r en it g payload tid race release ok decisions stores prefixRoots returned cat

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra
