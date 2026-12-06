module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds

open GuardBinding Semantics

variable {t : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {b : Capture}

private theorem trueBound (v : Valuation) (n : String) (z : Int)
    (h : observe v (eq (Decision.iv n) (Decision.lit z)) = some (.bool true)) :
    v.int (Decision.wireName n) = z := by
  have lhs : eval v 63 (Decision.iv n) = some (.int (v.int (Decision.wireName n))) := rfl
  have rhs : eval v 63 (Decision.lit z) = some (.int z) := by simp [Decision.lit, Decision.app, eval]
  change (do return Value.bool (decide ((← eval v 63 (Decision.iv n)) =
    (← eval v 63 (Decision.lit z))))) = some (.bool true) at h
  simpa [lhs, rhs] using h

theorem forcesProof (l : Linked s m b) (v : Valuation) (sat : Holds b v) :
    Decision.Bounds v k.shape.global.observed.lo k.shape.global.observed.hi ∧
      k.shape.global.observed.lo ≤ 0 ∧ 1 ≤ k.shape.global.observed.hi := by
  obtain ⟨lo,hi⟩ := sat
  rw [l.minTerm] at lo
  rw [l.maxTerm] at hi
  rw [l.minShape, l.maxShape]
  exact ⟨⟨trueBound v _ _ lo, trueBound v _ _ hi⟩, by decide, by decide⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds
