module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Example.Defs

/-! # Programs with a duplicate key and with no query -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Auto.Example

open Native.Example (LeafOp)
open Adaptive.Example (threeAtoms sendX sendY)
open Surface.Example (Prog atX)

/-- Ask `test x` twice and branch on the second answer. -/
def twice : Prog :=
  .query .test rfl rfl atX (.query .test rfl rfl atX (.branch 0 (.leaf sendX) (.leaf sendY)))

/-- Ask `test x` once. -/
def once : Prog := .query .test rfl rfl atX (.branch 0 (.leaf sendX) (.leaf sendY))

/-- A program with no query. -/
def plain : Prog := .leaf sendX

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Auto.Example
