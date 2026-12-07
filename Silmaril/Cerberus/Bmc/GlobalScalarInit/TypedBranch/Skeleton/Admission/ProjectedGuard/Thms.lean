module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Check.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.ReadBinding.Guard.Linked.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission

open _root_.Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected
open ExactRf.Semantics

/-- Use the single valuation produced by admission for both the linked
source assertions and the actual projected guard terms. -/
theorem projectedArms {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream}
    {es : List Emission} {k : Certificate tc o first u es} {d : Dependencies.Capture}
    {m : MemoryAssertions.Capture} {i : Inputs} {s : Dependencies.StaticActivity k d i.guard}
    {l : ExactRf.Linked s m i.rf} (rf : Attributed l)
    (ptr : PointerSupport.Semantics.Attributed s m i.location i.pointer)
    (write : WritePayload.Semantics.Attributed k.shape m i.pointer i.write)
    (target : TargetBounds.Linked s m i.bounds)
    (load : ReadBinding i.graph 0) (yes : EventGuardBinding i.graph 3) (no : EventGuardBinding i.graph 4)
    {a : Slice} {e : Enumerator.Capture} {it : Enumerator.Iteration} {t : Table}
    (ok : check a e it i = some t) :
    ∃ z, eval t.valuation.rf i.graph.ast 40 load.primitive.term = some (.loadedInt (.specified z)) ∧
      eval t.valuation.rf i.graph.ast 40 yes.source.guardTerm = some (.bool (decide (z = k.shape.body.compare))) ∧
      eval t.valuation.rf i.graph.ast 40 no.source.guardTerm = some (.bool (!decide (z = k.shape.body.compare))) := by
  obtain ⟨⟨bind, setup, ps, _, ws, rs, _⟩, _⟩ := sound a e it i t ok
  exact load.activatesLinkedArms yes no rf ptr write target t.valuation.rf rs ps ws setup bind

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission
