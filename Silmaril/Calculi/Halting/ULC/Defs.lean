module

public import Silmaril.Logic.Halting.Institution.Defs
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.CallByName

/-! # Halting for closed CSLib untyped lambda terms -/

@[expose] public section

namespace Silmaril.Calculi.Halting.ULC

open Silmaril.Logic.Halting
open Cslib.LambdaCalculus.LocallyNameless.Untyped

/-- A closed program in CSLib's locally nameless syntax. Use a closed application
to express invocation on an argument. -/
structure ClosedTerm where
  term : Term Nat
  locallyClosed : term.LC
  noFreeVariables : term.fv = ∅

/-- Call-by-name convergence to a weak-head value. The witness is the body
of the resulting abstraction. -/
def computation : Computation.{0, 0} ClosedTerm where
  Witness _ := Term Nat
  accepts p body := Relation.ReflTransGen Term.CBN p.term (.abs body)

/-- The closed call-by-name halting model. -/
def family : ModelFamily.{0} := ModelFamily.single computation

end Silmaril.Calculi.Halting.ULC
