module

public import Silmaril.SSA.SSAClosure.Examples.Escape.Defs
import Silmaril.Proofs.SSA.SSAClosure.Escape

/-! # Return a closure, then invoke it outside the maker's scope -/

public section

namespace SSA.Closure.Escape

open Parameters.Higher.Examples (escape)

/-- The single captured parameter is computed from the original reference graph. -/
theorem saved_fields :
    Scope.fields (escape false) all bind (some .saved) = [bind (some .maker)] :=
  Proofs.saved_fields

/-- The maker of the saved closure need not dominate the eventual caller
in the reference graph. There is a direct entry path to the receiver. -/
theorem maker_not_dom_receiver : ¬ (escape false).flow.Dom (some .maker) (some .receiver) := by
  intro h
  have := h [some .receiver, none] (.snoc (.nil _) (.inl rfl))
  simp at this

theorem saved_value (x : Nat) : program.results machine ((), x) = {x} :=
  Proofs.saved_value x

theorem compiled_value (x : Nat) :
    machine.model.interpL program.strict.domRegion.direct ((), x) = {Sum.inr x} :=
  (program.dominator_results machine ((), x)).trans
    ((congrArg (fun xs => Sum.inr '' xs) (saved_value x)).trans Set.image_singleton)

/-- Relate actual ordinary SSA behavior to the public direct-style
interpreter on every numeric input and every sufficient fuel bound. -/
theorem corresponds (k x y : Nat) :
    Sum.inr y ∈ machine.model.interpL program.strict.domRegion.direct ((), x) ↔
      (escape false).run (k + 4) (.atom x) = some (.atom y) := by
  erw [compiled_value, Parameters.Higher.Examples.saved_value]
  simp
  exact ⟨fun h => (Sum.inr.inj h).symm, fun h => congrArg Sum.inr h.symm⟩

end SSA.Closure.Escape
