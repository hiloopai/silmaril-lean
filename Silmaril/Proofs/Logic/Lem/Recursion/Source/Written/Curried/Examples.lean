module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Examples
import all Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Examples

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Examples.Proofs
open Reconstruction.Whole
set_option maxRecDepth 8000

theorem covered (isa : Bool) : HasTrees isa := by
  let d := linked isa
  let r := (Reader.ordinary (some d.prepared.rules)).union (E := all _) (K := Matches _) (standardReader d.prepared)
  refine r.covers _ rfl ?_
  cases isa <;> decide +kernel

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Examples.Proofs
