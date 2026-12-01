module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis.Example

/-! # Three lookups in different orders before a request

`findFirst` tests `find(x)` and then `look(x)` or `peek(x)`. `lookFirst`
tests `look(x)` and then `find(x)` on one path only. The union basis has
three keys.
- `complete`: `basis_iff` applies to any spine leaves of these two trees,
  with their different orders and omitted tests.
- `find_ne_look`: sending the selected `find` payload is separated from
  sending the selected `look` payload. The admissible choice is
  `find(input 0) = inl (input 5)`, `look(input 0) = inl (input 6)`.
- `omit_equal`, `omit_valid`: testing `look(x)` and sending `a` on both of
  its branches is natively, hence validly, the program that omits `look(x)`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis.Example

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pureSum : PureSum (α := Unit) (Φ := TriOp) false := ExampleProofs.pureSum

theorem complete (F : findFirst.SFill .unit) (F' : lookFirst.SFill .unit)
    (hF : findFirst.SpineOK false F) (hF' : lookFirst.SpineOK false F') :
    AbortEquiv false Γ₀ oneAtom (findFirst.term (.id _) (findFirst.toFill F))
        (lookFirst.term (.id _) (lookFirst.toFill F')) .unit ↔
      ValidAt false (findFirst.derivation (.id _) (findFirst.toFill F))
        (lookFirst.derivation (.id _) (lookFirst.toFill F')) :=
  basis_iff pureSum findFirst lookFirst F F' ExampleProofs.findFirst_pure
    ExampleProofs.lookFirst_pure hF hF'

theorem find_ne_look :
    ¬ ValidAt false (findFirst.derivation (.id _) (findFirst.toFill findFirstSend))
      (lookFirst.derivation (.id _) (lookFirst.toFill lookFirstSend)) :=
  ExampleProofs.find_ne_look

theorem find_ne_look_native :
    ¬ AbortEquiv false Γ₀ oneAtom (findFirst.term (.id _) (findFirst.toFill findFirstSend))
      (lookFirst.term (.id _) (lookFirst.toFill lookFirstSend)) .unit :=
  fun h => find_ne_look ((complete _ _ ExampleProofs.findFirstSend_ok
    ExampleProofs.lookFirstSend_ok).mp h)

theorem omit_equal :
    Equiv false Γ₀ oneAtom (findFirst.term (.id _) (findFirst.toFill findFirstA))
      (findPeek.term (.id _) (findPeek.toFill findPeekA)) .unit :=
  ExampleProofs.omit_equal

theorem omit_valid :
    ValidAt false (findFirst.derivation (.id _) (findFirst.toFill findFirstA))
      (findPeek.derivation (.id _) (findPeek.toFill findPeekA)) :=
  validAt_of_abortEquiv _ _ (.equiv omit_equal)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis.Example
