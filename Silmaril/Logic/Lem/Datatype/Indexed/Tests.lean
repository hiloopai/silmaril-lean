module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

namespace Silmaril.Logic.Lem.Datatype.Indexed.Tests
open Elaboration

private def source := "type v 'a 'b 'c
  = J of 'a
  | K of 'b
  | L of (w 'c)
and w 'a =
  | M of ('a -> 'a) * v nat nat nat"

private def client := "open import Schema
  val x : nat -> v bool bool bool
  let x n = L (M (fun b -> b) (J n))"

private def run (t : Surface.Target) (defs use : String) : String :=
  match Standard.linkSources t [("client.lem", use), ("schema.lem", defs)] with
  | .ok d => "PASS " ++ reprStr (d.development.claims.map Claim.run)
  | .error d => d.message

#guard run .hol source client == "PASS []"
#guard run .isabelle source client == "PASS []"

private def cycle := "type x 'a =
  | N of y 'a
and y 'a =
  | O of x 'a"

#guard (run .hol cycle "open import Schema").contains "finite constructor"
#guard (run .hol "type t 'a = Bad of t (t 'a) | End" "open import Schema").contains "unsupported recursive"

end Silmaril.Logic.Lem.Datatype.Indexed.Tests
