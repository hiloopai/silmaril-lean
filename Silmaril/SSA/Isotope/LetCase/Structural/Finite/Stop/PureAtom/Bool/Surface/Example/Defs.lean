module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive.Example.Defs

/-! # Adaptive programs in the surface grammar

`switching` asks `test a`, then `test (sel 0 x y)`, whose argument depends on
the first answer. On a negative second answer it asks `test x` again, which
repeats a key on the `test a` path. `staged` asks `test a` and then branches
to explicit queries.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Example

open LocallyNameless (Tm)
open Native.Example (LeafOp)
open Adaptive.Example (threeAtoms ops args sendX sendY sendA)

abbrev Prog := AProg LeafOp false threeAtoms (.unit : Ty Unit) 0

/-- Atoms as argument expressions. -/
def atA {h : Nat} : AExpr threeAtoms h (.base ()) := .sym (.var 2 () rfl)
def atX {h : Nat} : AExpr threeAtoms h (.base ()) := .sym (.var 1 () rfl)
def atY {h : Nat} : AExpr threeAtoms h (.base ()) := .sym (.var 0 () rfl)

/-- Key lookup: `test` on atom slot `j` is key `rev j`. -/
def idx (f : LeafOp) (v : Symbol threeAtoms (instrSrc (τ := Ty Unit) f)) : Fin 3 :=
  match v.term (Φ := LeafOp) with
  | .bv j => Fin.rev j
  | _ => 0

def switching : Prog :=
  .query .test rfl rfl atA
    (.query .test rfl rfl (.sel 0 atX atY)
      (.branch 0 (.leaf sendX)
        (.query .test rfl rfl atX (.branch 0 (.leaf sendY) (.leaf sendA)))))

def staged : Prog :=
  .query .test rfl rfl atA
    (.branch 0
      (.query .test rfl rfl atX (.branch 0 (.leaf sendX) (.leaf sendA)))
      (.query .test rfl rfl atY
        (.branch 0 (.leaf sendX)
          (.query .test rfl rfl atX (.branch 0 (.leaf sendY) (.leaf sendA))))))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Example
