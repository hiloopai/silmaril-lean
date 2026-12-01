module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Auto.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Auto.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Example.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Auto.Example

/-! # Table-free completeness on concrete programs

No key table or coverage proof is supplied below.
- `switching_iff_staged`: the adaptive program and the staged program of
  `Surface.Example`, through `surface_iff_auto`.
- Duplicate key: `twice` asks `test x` twice on one path, and `once` asks it
  once. They are natively equal (`twice_equiv_once`), hence valid-equal
  (`twice_valid_once`). In the computed table the repeated key is one entry.
- Zero queries: `plain_iff` instantiates the leaf case for a query-free
  program.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Auto.Example

open LocallyNameless (AbortEquiv Derivation)
open Reply (Γ₀)
open Stop.Pure (ValidAt)
open Native.Example (LeafOp pureSum)
open Adaptive.Example (threeAtoms threeAtoms_atomic)
open Surface.Example (switching staged Prog)

theorem switching_iff_staged (d : Derivation LeafOp Γ₀ threeAtoms switching.term .unit)
    (e : Derivation LeafOp Γ₀ threeAtoms staged.term .unit) :
    AbortEquiv false Γ₀ threeAtoms switching.term staged.term .unit ↔ ValidAt false d e :=
  surface_iff_auto pureSum threeAtoms_atomic switching staged d e

theorem twice_equiv_once : AbortEquiv false Γ₀ threeAtoms twice.term once.term .unit :=
  ExampleProofs.twice_equiv_once

theorem twice_valid_once (d : Derivation LeafOp Γ₀ threeAtoms twice.term .unit)
    (e : Derivation LeafOp Γ₀ threeAtoms once.term .unit) : ValidAt false d e :=
  (surface_iff_auto pureSum threeAtoms_atomic twice once d e).mp twice_equiv_once

theorem plain_iff (Q : Prog) (d : Derivation LeafOp Γ₀ threeAtoms plain.term .unit)
    (e : Derivation LeafOp Γ₀ threeAtoms Q.term .unit) :
    AbortEquiv false Γ₀ threeAtoms plain.term Q.term .unit ↔ ValidAt false d e :=
  surface_iff_auto pureSum threeAtoms_atomic plain Q d e

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Auto.Example
