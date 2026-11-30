module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms
public import Silmaril.Logic.Halting.Institution.Defs

/-! # Halting for closed binary lambda terms -/

@[expose] public section

namespace Silmaril.Calculi.Halting.BinaryLambda

open Silmaril.Calculi.BusyBeaver.BinaryLambda
open Silmaril.Logic.Halting

/-- A native program whose de Bruijn indices are all in scope. -/
structure ClosedTerm where
  term : Term
  closed : Closed term

/-- Leftmost full β-normalization. The witness records the exact number of
contractions and the resulting β-normal form. -/
def computation : Computation.{0, 0} ClosedTerm where
  Witness _ := Nat × Term
  accepts p w := HaltsIn p.term w.1 w.2

/-- The native model for closed binary lambda programs. -/
def family : ModelFamily.{0} := ModelFamily.single computation

end Silmaril.Calculi.Halting.BinaryLambda
