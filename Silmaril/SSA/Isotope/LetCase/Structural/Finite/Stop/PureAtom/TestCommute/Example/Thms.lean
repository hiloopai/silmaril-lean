module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute.Example

/-! # Two lookups in either order before a request

`findLook` tests `find(x)` then `look(x)`; `lookFind` tests them in the
opposite order. Each leaf is a request spine whose argument is a matched
payload.
- `complete`: `commute_iff` applies to any spine leaves for the two orders.
- `reorder_equal`, `reorder_valid`: send `a` if `find(x)` finds it,
  otherwise `b` if `look(x)` finds it. The two orders of this program are
  natively, hence validly, equal. The reachable request argument depends on
  the reordered payloads.
- `find_ne_look`: changing the reachable request argument from `a` to `b`,
  across the two orders, separates the programs.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute.Example

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pureSum : PureSum (α := Unit) (Φ := TwoOp) false := ExampleProofs.pureSum

theorem complete (G : findLook.SpineFill .unit) (G' : lookFind.SpineFill .unit)
    (hG : findLook.SpineOK false G) (hG' : lookFind.SpineOK false G') :
    AbortEquiv false Γ₀ oneAtom (findLook.spineTerm G) (lookFind.spineTerm G') .unit ↔
      ValidAt false (findLook.spineDerivation G) (lookFind.spineDerivation G') :=
  commute_iff pureSum find_trg look_trg rfl rfl ExampleProofs.keys_ne G G' hG hG'

theorem reorder_equal :
    Equiv false Γ₀ oneAtom (findLook.spineTerm findLookA) (lookFind.spineTerm lookFindA) .unit :=
  ExampleProofs.reorder_equal

theorem reorder_valid :
    ValidAt false (findLook.spineDerivation findLookA) (lookFind.spineDerivation lookFindA) :=
  validAt_of_abortEquiv _ _ (.equiv reorder_equal)

theorem find_ne_look :
    ¬ ValidAt false (findLook.spineDerivation findLookA) (lookFind.spineDerivation lookFindB) :=
  ExampleProofs.find_ne_look

theorem find_ne_look_native :
    ¬ AbortEquiv false Γ₀ oneAtom (findLook.spineTerm findLookA) (lookFind.spineTerm lookFindB) .unit :=
  fun h => find_ne_look ((complete _ _ ExampleProofs.findLookA_ok ExampleProofs.lookFindB_ok).mp h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute.Example
