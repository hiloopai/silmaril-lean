module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Open.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Open.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Open.Example

/-! # An earlier compound input, inspected with a later input present

- `pick_pair`: `p : atom × atom` is moved past the later `y` and opened at
  its shape `(a, b)`; both openings are in the fragment.
- `complete`: `pair_iff` for `pick` and `pickB`.
- `pick_separates`: keeping `a` or `b` differs, at `p = (input 2, input 1)`
  with `look(input 1) = inl`.
- `dead_pair`, `dead_complete`: over `e : empty, x : atom`, the opening of
  `e` has no shape.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.OpenExample

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := CpOp) false := ExampleProofs.pureSum

theorem pick_pair : OpenPair (false : Bool) inputs .unit pick pickB := ExampleProofs.pick_pair

theorem complete (d₁ : Derivation CpOp Γ₀ inputs pick .unit) (d₂ : Derivation CpOp Γ₀ inputs pickB .unit) :
    AbortEquiv false Γ₀ inputs pick pickB .unit ↔ ValidAt false d₁ d₂ :=
  ExampleProofs.complete d₁ d₂

theorem pick_separates (d₁ : Derivation CpOp Γ₀ inputs pick .unit) (d₂ : Derivation CpOp Γ₀ inputs pickB .unit) :
    ¬ ValidAt false d₁ d₂ :=
  ExampleProofs.pick_separates d₁ d₂

theorem dead_pair : OpenPair (false : Bool) deadInputs .unit deadKeep deadUnit := ExampleProofs.dead_pair

theorem dead_complete (d₁ : Derivation CpOp Γ₀ deadInputs deadKeep .unit)
    (d₂ : Derivation CpOp Γ₀ deadInputs deadUnit .unit) :
    AbortEquiv false Γ₀ deadInputs deadKeep deadUnit .unit ↔ ValidAt false d₁ d₂ :=
  ExampleProofs.dead_complete d₁ d₂

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.OpenExample
