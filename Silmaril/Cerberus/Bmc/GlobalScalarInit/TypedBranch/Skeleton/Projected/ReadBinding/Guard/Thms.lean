module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.ReadBinding.Guard.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.ProjectedGuardBinding

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected

open ExactRf.Semantics

/-- The projected load evaluates to the specified guard input and the
actual Common arm guards are complementary, driven by the typed comparison
in the queued guard slice. No observed guard or payload readout is a premise. -/
theorem ReadBinding.activatesArms {e : Execution} (b : ReadBinding e 0)
    {c : ExactRf.Capture} {g : GuardBinding.Capture} {v : Valuation} {lo hi cmp z : Int}
    (h : GuardPremises c g v lo hi cmp z) :
    eval v e.ast 40 b.primitive.term = some (.loadedInt (.specified z)) ∧
      v.act 3 = decide (z = cmp) ∧ v.act 4 = !decide (z = cmp) := guardActivationProof b h

theorem EventGuardBinding.evalGuard {e : Execution} {i : Event}
    (b : EventGuardBinding e i) (v : Valuation) :
    eval v e.ast 40 b.source.guardTerm = some (.bool (v.act i.val)) := eventGuardProof b v

/-- Both actual projected arm guard terms, not just the abstract activity
bits, evaluate from the realized load in the same supplied valuation. -/
theorem ReadBinding.activatesProjectedArms {e : Execution} (b : ReadBinding e 0)
    (yes : EventGuardBinding e 3) (no : EventGuardBinding e 4)
    {c : ExactRf.Capture} {g : GuardBinding.Capture} {v : Valuation} {lo hi cmp z : Int}
    (h : GuardPremises c g v lo hi cmp z) :
    eval v e.ast 40 b.primitive.term = some (.loadedInt (.specified z)) ∧
      eval v e.ast 40 yes.source.guardTerm = some (.bool (decide (z = cmp))) ∧
      eval v e.ast 40 no.source.guardTerm = some (.bool (!decide (z = cmp))) := by
  obtain ⟨read, y, n⟩ := b.activatesArms h
  exact ⟨read, y ▸ yes.evalGuard v, n ▸ no.evalGuard v⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected
