module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefix.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefix.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefix.Example

/-! # A nested shape request after a pin and an intervening request

- `complete`: `prefix_shape_iff` for `prog retest` against any program with
  the same prefix and, below it, any effectful request dispatching to
  control trees at every reply shape.
- `pruned_equal`: under the prefix's pin `look(x) = inl y`, re-testing
  `look(x)` inside the shape branch `inl (a, b)` is natively redundant. This
  is a whole-program equality: the pin reaches the branch past the request
  `ping(y)`, the shape request `fetch(z)` and the dispatch.
- `retest_open_differs`: the two open branches at `inl (a, b)` are not
  validly equal, so the equality above holds only under the pin.
- `changed_separates` (and `_native`): keeping `a` instead of `b` at
  `inl (a, b)` separates, by descent through the pin, the intervening
  request and the shape request to the branch.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefixExample

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := PxOp) false := ExampleProofs.pureSum

theorem complete (g' : PxOp) (a' : Symbol ctx3 (instrSrc (τ := Ty Unit) g'))
    (hg' : ¬ IsPure (false : Bool) g')
    (U : (s : Shape (instrTrg (τ := Ty Unit) g')) → ControlTree PxOp (s.extend ctx3).2)
    (G : ∀ s, (U s).Fill .unit) (oU : ∀ s, (U s).OpsOK (false : Bool)) (rU : ∀ s, (U s).RetOK false (G s))
    (d₁ : Derivation PxOp Γ₀ ctx3 (hole retest retestF) .unit)
    (d₂ : Derivation PxOp Γ₀ ctx3 (.let₁ (.op g' a'.term) (Shape.disp _ ctx3 (fun s => (U s).term (G s)))) .unit) :
    AbortEquiv false Γ₀ oneAtom (prog retest retestF)
        (pre.fill (.let₁ (.op g' a'.term) (Shape.disp _ ctx3 (fun s => (U s).term (G s))))) .unit ↔
      ValidAt false (pre.fillD d₁) (pre.fillD d₂) :=
  ExampleProofs.complete g' a' hg' U G oU rU d₁ d₂

theorem pruned_equal : Equiv false Γ₀ oneAtom (prog retest retestF) (prog pruned prunedF) .unit :=
  ExampleProofs.pruned_equal

theorem retest_open_differs :
    ¬ ValidAt false ((retest shAB).derivation (retestF shAB)) ((pruned shAB).derivation (prunedF shAB)) :=
  ExampleProofs.retest_open_differs

theorem changed_separates (d₂ : Derivation PxOp Γ₀ ctx3 (hole pruned prunedF) .unit)
    (d₃ : Derivation PxOp Γ₀ ctx3 (hole changed changedF) .unit) :
    ¬ ValidAt false (pre.fillD d₂) (pre.fillD d₃) :=
  ExampleProofs.changed_separates d₂ d₃

theorem changed_separates_native :
    ¬ AbortEquiv false Γ₀ oneAtom (prog retest retestF) (prog changed changedF) .unit :=
  ExampleProofs.changed_separates_native

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefixExample
