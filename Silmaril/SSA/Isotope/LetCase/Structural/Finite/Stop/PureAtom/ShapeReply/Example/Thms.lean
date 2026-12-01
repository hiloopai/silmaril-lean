module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply.Example

/-! # A nested sum-of-product reply, inspected and used whole

- `shapeFrag_t`, `shapeFrag_rebuilt`, `shapeFrag_changed`: at the reply shapes
  `inl (a, b)` and `inr c`, each continuation is in the fragment; the case on
  `r`, the destructuring of the payload, and the whole use `keep(r)` become
  beta steps and a symbolic argument. No normal form is supplied.
- `complete_t`: `shape_iff` for `t` against any program that sends one
  effectful request first with a continuation in the fragment at every
  reply shape.
- `rebuilt_equal`: keeping the whole reply equals keeping it rebuilt from its
  components; both openings reduce natively to the same program at each
  shape, and shape extensionality reassembles.
- `changed_separates` (and `_native`): keeping `inl (a, a)` instead of the
  reply separates, at the reply `inl (input 5, input 7)` with
  `look(input 7) = inl`.
- `halt_equal`: after `halt`, whose reply is empty, any continuations are
  equal; `halt_observed`, `halt_not_unit`: the request is still observed.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := ShOp) false := ExampleProofs.pureSum

theorem shapeFrag_t : ShapeFrag (false : Bool) oneAtom ShOp.fetch tBody := ExampleProofs.shapeFrag_t
theorem shapeFrag_rebuilt : ShapeFrag (false : Bool) oneAtom ShOp.fetch tRebuiltBody :=
  ExampleProofs.shapeFrag_rebuilt
theorem shapeFrag_changed : ShapeFrag (false : Bool) oneAtom ShOp.fetch tChangedBody :=
  ExampleProofs.shapeFrag_changed
theorem shapeFrag_halt (k : Tm Empty ShOp 2) : ShapeFrag (false : Bool) oneAtom ShOp.halt k :=
  ExampleProofs.shapeFrag_halt k

theorem complete_t (g' : ShOp) (a' : Symbol oneAtom (instrSrc (τ := Ty Unit) g'))
    {u : Tm Empty ShOp 2} (du : Derivation ShOp Γ₀ (oneAtom.snoc (instrTrg (τ := Ty Unit) g')) u .unit)
    (hg' : ¬ IsPure (false : Bool) g') (hu : ShapeFrag (false : Bool) oneAtom g' u) :
    AbortEquiv false Γ₀ oneAtom t (.let₁ (.op g' a'.term) u) .unit ↔
      ValidAt false dT (.let₁ (.op (f := g') a'.derivation) du) :=
  ExampleProofs.complete_t g' a' du hg' hu

theorem rebuilt_equal : AbortEquiv false Γ₀ oneAtom t tRebuilt .unit := ExampleProofs.rebuilt_equal
theorem changed_separates : ¬ ValidAt false dT dTChanged := ExampleProofs.changed_separates
theorem changed_separates_native : ¬ AbortEquiv false Γ₀ oneAtom t tChanged .unit :=
  ExampleProofs.changed_separates_native
theorem halt_equal : AbortEquiv false Γ₀ oneAtom hUnit hKeep .unit := ExampleProofs.halt_equal
theorem halt_observed : ¬ ValidAt false dHUnit dT := ExampleProofs.halt_observed
theorem halt_not_unit :
    ¬ ValidAt false dHUnit (Derivation.unit (Φ := ShOp) (Γ := Γ₀) (β := oneAtom)) :=
  ExampleProofs.halt_not_unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply.Example
