module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Pin.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Pin.Example

/-! # A compound pure payload pinned by its shape, re-tested after a request

A regression for the proof-level symbolic pin closure
(`ShapeTreeProofs.SCtx`, `known_subst`, `desc`):

- `retest_pruned`: under the pin `pick(x) = inl (a, b)`, opened at the pair
  shape, after the request `r ← get(x)`, re-testing `pick(x)` is natively
  equivalent to the constructed whole symbol's branch, `keep(b)`.
- `onReply_differs` (and `_native`): the same test on the reply `r` is a
  different key, even though `r` may alias `x`; descent through the pin and
  the request separates it from `keep(b)`.
- `retest_ne_onReply`: hence the two re-tests are not equivalent.

These are fixed programs. Compound pure payloads are not yet covered by the
`ShapeTree` comparator's completeness theorem.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PinExample

open LocallyNameless (AbortEquiv Derivation)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := RbOp) false := ExampleProofs.pureSum

theorem retest_pruned : AbortEquiv false Γ₀ oneAtom (progOf retest) (progOf keepB) .unit :=
  ExampleProofs.retest_pruned

theorem onReply_differs (d₁ : Derivation RbOp Γ₀ oneAtom (progOf onReply) .unit)
    (d₂ : Derivation RbOp Γ₀ oneAtom (progOf keepB) .unit) : ¬ ValidAt false d₁ d₂ :=
  ExampleProofs.onReply_differs d₁ d₂

theorem onReply_native : ¬ AbortEquiv false Γ₀ oneAtom (progOf onReply) (progOf keepB) .unit :=
  ExampleProofs.onReply_native

theorem retest_ne_onReply : ¬ AbortEquiv false Γ₀ oneAtom (progOf retest) (progOf onReply) .unit :=
  ExampleProofs.retest_ne_onReply

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PinExample
