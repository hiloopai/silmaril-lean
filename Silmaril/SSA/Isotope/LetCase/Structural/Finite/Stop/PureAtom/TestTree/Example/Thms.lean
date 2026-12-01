module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree.Example

/-! # Two lookups in opposite orders

`findFirst` tests `find(x)` then `look(x)`; `lookFirst` tests them in the
opposite order. Each omits a test on its `inr` path.
- `complete`: `tests_iff` applies to any two fills of these trees with
  product-calling bodies.
- `find_ne_look`: sending the `find` payload from `findFirst` is separated
  from sending the `look` payload from `lookFirst`. The proof uses the
  admissible choice `find(input 0) = inl (input 5)`,
  `look(input 0) = inl (input 6)`.
- `ignore_equiv`, `ignore_valid`: testing `look(x)` and ignoring its answer
  is natively, hence validly, the program that does not test it. This is
  native case insertion.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree.Example

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pureSum : PureSum (α := Unit) (Φ := TestOp) false := ExampleProofs.pureSum

theorem complete (F : findFirst.Fill .unit) (F' : lookFirst.Fill .unit)
    (hF : findFirst.BodiesOK false F) (hF' : lookFirst.BodiesOK false F') :
    AbortEquiv false Γ₀ oneAtom (findFirst.term (BoundCtx.Renaming.id _) F)
        (lookFirst.term (BoundCtx.Renaming.id _) F') .unit ↔
      ValidAt false (findFirst.derivation (BoundCtx.Renaming.id _) F)
        (lookFirst.derivation (BoundCtx.Renaming.id _) F') :=
  tests_iff pureSum findFirst lookFirst F F' ExampleProofs.findFirst_pure
    ExampleProofs.lookFirst_pure hF hF'

theorem findFirstAt_ok (j : Fin 3) (hj : twoCtx.get j = .base ()) :
    findFirst.BodiesOK false (findFirstAt j hj) := ExampleProofs.findFirstAt_ok j hj

theorem lookFirstAt_ok (j : Fin 3) (hj : twoCtx.get j = .base ()) :
    lookFirst.BodiesOK false (lookFirstAt j hj) := ExampleProofs.lookFirstAt_ok j hj

theorem find_ne_look :
    ¬ ValidAt false (findFirst.derivation (BoundCtx.Renaming.id _) (findFirstAt 1 rfl))
      (lookFirst.derivation (BoundCtx.Renaming.id _) (lookFirstAt 1 rfl)) :=
  ExampleProofs.find_ne_look

/-- Hence the two orders are not natively equal either. -/
theorem find_ne_look_native :
    ¬ AbortEquiv false Γ₀ oneAtom (findFirst.term (BoundCtx.Renaming.id _) (findFirstAt 1 rfl))
      (lookFirst.term (BoundCtx.Renaming.id _) (lookFirstAt 1 rfl)) .unit :=
  fun h => find_ne_look ((complete _ _ (findFirstAt_ok 1 rfl) (lookFirstAt_ok 1 rfl)).mp h)

theorem ignore_equiv :
    Equiv false Γ₀ oneAtom (findFirst.term (BoundCtx.Renaming.id _) findFirstIgnore)
      (findOnly.term (BoundCtx.Renaming.id _) findOnlySend) .unit :=
  ExampleProofs.ignore_equiv

theorem ignore_valid :
    ValidAt false (findFirst.derivation (BoundCtx.Renaming.id _) findFirstIgnore)
      (findOnly.derivation (BoundCtx.Renaming.id _) findOnlySend) :=
  validAt_of_abortEquiv _ _ (.equiv ignore_equiv)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree.Example
