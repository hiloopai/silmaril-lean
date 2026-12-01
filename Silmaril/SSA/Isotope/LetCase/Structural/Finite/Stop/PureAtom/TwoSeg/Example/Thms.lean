module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg.Example

/-! # Tests before and after a request

- `complete`: `twoseg_iff` applies to any `findOnly` and `lookFind` programs
  with request leaves satisfying `ReqOK`, for instance `oneFirst`,
  `twoFirst` and `twoFirstX` (`fills_ok`).
- `orders_equal`, `orders_valid`: `oneFirst` and `twoFirst` test in
  different orders before and after the reachable payload-dependent request
  `relay(a)`, with the reply-keyed `find(r)` afterwards. They are natively,
  hence validly, equal.
- `payload_ne_input`: relaying the selected payload `a` is separated from
  relaying the input `x`. The admissible choice is
  `find(input 0) = inl (input 5)`, `look(input 0) = inl (input 6)`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg.Example

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pureSum : PureSum (α := Unit) (Φ := SegOp) false := ExampleProofs.pureSum

theorem fills_ok :
    findOnly.ReqOK false oneFirst ∧ lookFind.ReqOK false twoFirst ∧ lookFind.ReqOK false twoFirstX :=
  ⟨ExampleProofs.oneFirst_ok, ExampleProofs.twoFirst_ok, ExampleProofs.twoFirstX_ok⟩

theorem complete (F : findOnly.RFill .unit) (F' : lookFind.RFill .unit)
    (hF : findOnly.ReqOK false F) (hF' : lookFind.ReqOK false F') :
    AbortEquiv false Γ₀ oneAtom (findOnly.term (.id _) (findOnly.toFillR F))
        (lookFind.term (.id _) (lookFind.toFillR F')) .unit ↔
      ValidAt false (findOnly.derivation (.id _) (findOnly.toFillR F))
        (lookFind.derivation (.id _) (lookFind.toFillR F')) :=
  twoseg_iff pureSum findOnly lookFind F F' ExampleProofs.findOnly_pure ExampleProofs.lookFind_pure
    hF hF'

theorem orders_equal :
    Equiv false Γ₀ oneAtom (findOnly.term (.id _) (findOnly.toFillR oneFirst))
      (lookFind.term (.id _) (lookFind.toFillR twoFirst)) .unit :=
  ExampleProofs.orders_equal

theorem orders_valid :
    ValidAt false (findOnly.derivation (.id _) (findOnly.toFillR oneFirst))
      (lookFind.derivation (.id _) (lookFind.toFillR twoFirst)) :=
  validAt_of_abortEquiv _ _ (.equiv orders_equal)

theorem payload_ne_input :
    ¬ ValidAt false (findOnly.derivation (.id _) (findOnly.toFillR oneFirst))
      (lookFind.derivation (.id _) (lookFind.toFillR twoFirstX)) :=
  ExampleProofs.payload_ne_input

theorem payload_ne_input_native :
    ¬ AbortEquiv false Γ₀ oneAtom (findOnly.term (.id _) (findOnly.toFillR oneFirst))
      (lookFind.term (.id _) (lookFind.toFillR twoFirstX)) .unit :=
  fun h => payload_ne_input ((complete _ _ fills_ok.1 fills_ok.2.2).mp h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg.Example
