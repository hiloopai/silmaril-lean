module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Effect.Defs

/-! # Requests inside pair components

The operations of `EffectExample` over one input atom `x`:
- `pair12`: `(k1(x), k2(x))`, requests as pair components;
- `seq12`: `let y = k1(x) in let z = k2(x) in (y, z)`, its left-to-right
  sequencing;
- `pair21`: `let z = k2(x) in let y = k1(x) in (y, z)`, the same pair with
  the requests in the opposite order.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PairExample

open LocallyNameless (Tm)
open EffectExample (EOp)

abbrev PP : Ty Unit := .product (.base ()) (.base ())

def pair12 : Tm Empty EOp 1 := .pair (.op .k1 (.bv 0)) (.op .k2 (.bv 0))
def seq12 : Tm Empty EOp 1 := .let₁ (.op .k1 (.bv 0)) (.let₁ (.op .k2 (.bv 1)) (.pair (.bv 1) (.bv 0)))
def pair21 : Tm Empty EOp 1 := .let₁ (.op .k2 (.bv 0)) (.let₁ (.op .k1 (.bv 1)) (.pair (.bv 0) (.bv 1)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PairExample
