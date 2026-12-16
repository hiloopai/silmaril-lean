module

public import Silmaril.SSA.EggDiamond.Defs

/-! # Guarded comparison of a branched graph and an eager graph -/

public section
namespace Silmaril.SSA.EggDiamond

open AlgebraicSimulation PureEqSimulation PureEqSimulation.Example

variable {W E : Type}

/-- The graph theorem takes any checked data. It does not mention files, egg or search. -/
theorem compare_of_check {c : PureEq.Certificate}
    (ok : PureEq.check [premise] goal c = true)
    (M : Model (signature slots) W E) : Holds M (graphs admitted) := by
  apply checked_diamond ok
  intro x w h e he
  cases List.mem_singleton.mp he; exact h rfl

/-- The kernel reduces the checker against the independently written goal. -/
theorem accepted : PureEq.check [premise] goal exported = true := by decide +kernel

theorem valid (M : Model (signature slots) W E) : Holds M (graphs admitted) :=
  compare_of_check accepted M

/-- Even a logically equivalent reversed premise has the wrong binding. -/
theorem rejects_premises :
    PureEq.check [] goal exported = false ∧
    PureEq.check [⟨b, a⟩] goal exported = false := by decide +kernel

/-- A different valid equation over the same slots and premise cannot be substituted. -/
theorem rejects_outputs :
    PureEq.check [premise] ⟨goal.lhs, blend (scale b) a⟩ exported = false ∧
    PureEq.check [premise] goal certificate = false ∧
    PureEq.check [premise] rewriteArm exported = false := by decide +kernel

/-- With unequal inputs, the true arms of the two concrete graphs return 10 and 16. -/
theorem guard_needed : ¬ Holds concrete (graphs fun _ _ => True) := by
  intro h
  cases (h (true, inputs 3 5) () trivial).exit_eq
    (z := ((10, ()), [])) (y := ((16, ()), [])) ⟨3, rfl⟩ ⟨1, rfl⟩

end Silmaril.SSA.EggDiamond
