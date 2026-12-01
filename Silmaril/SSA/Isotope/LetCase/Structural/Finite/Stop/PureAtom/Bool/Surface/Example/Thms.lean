module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive.Example.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Example

/-! # Compiling a switching adaptive program

`switching` asks `test a`, then `test (sel 0 x y)`, and repeats `test x` on
one path. `staged` asks `test a` and then explicit queries.
- Both are covered by the key table `test a`, `test x`, `test y`.
- `switching` compiles to the cofactored tree, with the repeated `test x`
  interned to one index (`switching_compile`). `staged` compiles to the
  merged tree (`staged_compile`).
- The generic replay gives native equality of the two programs
  (`switching_equiv_staged`). `complete` instantiates `surface_iff`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Example

open LocallyNameless (AbortEquiv Derivation)
open Reply (Γ₀)
open Stop.Pure (ValidAt)
open Native.Example (LeafOp)
open Adaptive.Example (threeAtoms ops args)

theorem switching_covered : switching.Covered ops args idx Fin.elim0 :=
  ExampleProofs.switching_covered

theorem staged_covered : staged.Covered ops args idx Fin.elim0 :=
  ExampleProofs.staged_covered

theorem switching_compile : switching.compile idx Fin.elim0 = Adaptive.Example.cofactored :=
  ExampleProofs.switching_compile

theorem staged_compile : staged.compile idx Fin.elim0 = Adaptive.Example.merged :=
  ExampleProofs.staged_compile

theorem switching_equiv_staged :
    AbortEquiv false Γ₀ threeAtoms switching.term staged.term .unit :=
  ExampleProofs.switching_equiv_staged

theorem complete (d : Derivation LeafOp Γ₀ threeAtoms switching.term .unit)
    (e : Derivation LeafOp Γ₀ threeAtoms staged.term .unit) :
    AbortEquiv false Γ₀ threeAtoms switching.term staged.term .unit ↔ ValidAt false d e :=
  surface_iff Native.Example.pureSum Adaptive.Example.threeAtoms_atomic ops (fun _ => rfl)
    (fun _ => rfl) args Adaptive.Example.keys_injective idx switching staged switching_covered
    staged_covered d e

theorem switching_valid_staged (d : Derivation LeafOp Γ₀ threeAtoms switching.term .unit)
    (e : Derivation LeafOp Γ₀ threeAtoms staged.term .unit) : ValidAt false d e :=
  (complete d e).mp switching_equiv_staged

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Example
