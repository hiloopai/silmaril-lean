module

public import Silmaril.Logic.Lem.Elaboration.Defs
import Silmaril.Logic.Lem.Numeric.Adapter.Standard.Thms
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Qualified families on the standard linker's prepared datatype model -/

namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Integration
open Elaboration (Check Sources)

public def run (t : Surface.Target) (src : Sources) : Check (List Bool) :=
  (Standard.linkSources t src).map fun d => d.development.claims.map Elaboration.Claim.run

private def nominal := "
  type box ''w 'a = Box of vector 'a ''w
  type payload 'a ''w = box ''w 'a
  class (Select 'a) val keep : 'a -> bool end
  default_instance forall 'a. (Select 'a) let keep x = false end
  instance (Select bool) let keep b = b end
  val pack : forall 'a ''n. Select 'a; ''n >= 1 => vector 'a ''n -> payload bool 1
  let pack v = Box [|keep v.[0]|]
  val read : payload bool 1 -> bool
  let read b = match b with Box v -> v.[0] end
  val allBoxes : forall ''w. box ''w bool -> bool
  let allBoxes b = keep b
  assert readBack : read (pack [|true;false|])
  assert rejectBox : allBoxes (Box [|true;true|])"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t [("data.lem", nominal)]).toOption == some [true, false] &&
  !(run t [("data.lem", nominal.replace "payload bool 1" "payload bool 2")]).isOk

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Integration
