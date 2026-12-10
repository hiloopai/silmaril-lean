module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Ordered numeric matches at Num.natural on both standard targets -/

namespace Silmaril.Logic.Lem.Pattern.NominalNat.Tests
open Elaboration

private def numbers := "type natural type integer
  class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
  val naturalFromNumeral : numeral -> natural
  instance (Numeral natural) let fromNumeral n = naturalFromNumeral n end
  val naturalLessEqual : natural -> natural -> bool"

private def run (t : Surface.Target) (src : String) : Check (List Bool) :=
  (Standard.linkSources t [("num.lem", numbers)]).bind fun d =>
  (Standard.linkAfter d [("client.lem", "open import Num " ++ src)]).map fun c =>
    c.development.claims.map Claim.run

private def both (src : String) (expected : List Bool) :=
  [Surface.Target.hol, .isabelle].all fun t => (run t src).toOption == some expected

-- The last two rows overlap, and the first and last alone prove coverage.
#guard both "val f : natural -> bool
  let f = function 0 -> false | x + 2 -> naturalLessEqual x 25 | x + 1 -> false end
  assert zero : f 0 assert gap : f 1 assert bound : f 2 assert upper : f 27 assert over : f 28"
  [false, false, true, true, false]

-- A larger offset still matches without contributing a unary route.
#guard both "val f : natural -> natural
  let f = function x + 1000 -> x | x -> x end
  assert hit : naturalLessEqual (f 1098) 98 assert miss : naturalLessEqual (f 999) 98"
  [true, false]

#guard both "val f : (bool * natural) -> bool
  let f = function (true,0) -> true | (true,n + 1) -> false | (false,_) -> true end
  assert a : f (true,0) assert b : f (true,1) assert c : f (false,2)"
  [true, false, true]

private def rejects (src : String) :=
  (parseSources [("client.lem", src)]).isOk &&
    [Surface.Target.hol, .isabelle].all fun t => !(run t src).isOk

#guard rejects "val f : natural -> bool let f = function 0 -> false | x + 2 -> true end"
#guard rejects "val f : integer -> bool let f = function x + 1 -> true | _ -> false end"
#guard rejects "val f : natural -> nat let f = function x + 0 -> x end"
#guard rejects "val f : (natural * natural) -> bool let f = function (x + 1,x) -> true | _ -> false end"

end Silmaril.Logic.Lem.Pattern.NominalNat.Tests
