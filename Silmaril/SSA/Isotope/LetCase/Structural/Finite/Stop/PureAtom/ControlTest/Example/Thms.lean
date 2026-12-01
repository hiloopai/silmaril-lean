module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTest.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTest.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTest.Example

/-! # Opposite test orders after a request

The shared prefix is `case find(x) of inl a ⇒ r ← relay(a); leaf | …`. At
the leaf, each program tests the reply-keyed `find(r)` and the
payload-keyed `look(a)` in its own order.
- `complete`: `ControlTree.test_iff` applies to any fills satisfying
  `TestOK`, including the four below (`fills_ok`).
- `orders_equal`, `orders_valid`: `find(r)` then `look(a)`, versus `look(a)`
  then `find(r)`, both sending the `find(r)` payload whatever `look(a)`
  answers, are natively, hence validly, equal. This is native case
  insertion under the prefix request.
- `find_ne_look`: sending the `find(r)` payload is separated from sending
  the `look(a)` payload, in the opposite order. The admissible choice is
  `find(input 0) = inl (input 5)`, `find(input 7) = inl (input 8)`,
  `look(input 5) = inl (input 6)`, and the reply is `input 7`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTest.Example

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pureSum : PureSum (α := Unit) (Φ := SegOp) false := ExampleProofs.pureSum

theorem keysOK : tree.KeysOK false .root := ExampleProofs.keysOK

theorem fills_ok :
    tree.TestOK false .root (fill findLookIgnore) ∧ tree.TestOK false .root (fill lookFindIgnore) ∧
      tree.TestOK false .root (fill findLookFound) ∧ tree.TestOK false .root (fill lookFindLooked) :=
  ⟨ExampleProofs.fill_ok ExampleProofs.findLookIgnore_ok,
    ExampleProofs.fill_ok ExampleProofs.lookFindIgnore_ok,
    ExampleProofs.fill_ok ExampleProofs.findLookFound_ok,
    ExampleProofs.fill_ok ExampleProofs.lookFindLooked_ok⟩

theorem complete (F F' : tree.TestFill .unit) (hF : tree.TestOK false .root F)
    (hF' : tree.TestOK false .root F') :
    AbortEquiv false Γ₀ oneAtom (tree.testTerm F) (tree.testTerm F') .unit ↔
      ValidAt false (tree.testDerivation F) (tree.testDerivation F') :=
  ControlTree.test_iff pureSum tree F F' keysOK hF hF'

theorem orders_equal :
    Equiv false Γ₀ oneAtom (tree.testTerm (fill findLookIgnore)) (tree.testTerm (fill lookFindIgnore))
      .unit :=
  ExampleProofs.orders_equal

theorem orders_valid :
    ValidAt false (tree.testDerivation (fill findLookIgnore))
      (tree.testDerivation (fill lookFindIgnore)) :=
  validAt_of_abortEquiv _ _ (.equiv orders_equal)

theorem find_ne_look :
    ¬ ValidAt false (tree.testDerivation (fill findLookFound))
      (tree.testDerivation (fill lookFindLooked)) :=
  ExampleProofs.find_ne_look

theorem find_ne_look_native :
    ¬ AbortEquiv false Γ₀ oneAtom (tree.testTerm (fill findLookFound))
      (tree.testTerm (fill lookFindLooked)) .unit :=
  fun h => find_ne_look ((complete _ _ fills_ok.2.2.1 fills_ok.2.2.2).mp h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTest.Example
