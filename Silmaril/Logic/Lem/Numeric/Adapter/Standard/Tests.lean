module

import Silmaril.Logic.Lem.Numeric.Adapter.Standard.Thms
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Numeric ranges, unannotated slices and family calls through the default Lem linker -/

namespace Silmaril.Logic.Lem.Numeric.Adapter.Standard.Tests
open Elaboration (Check Claim)

private def direct := "
val pick : forall 'a ''i ''n ''w. ''w = ''i + ''n, ''n >= 1 =>
  vector 'a ''w -> vector bool ''i -> 'a
let pick xs pos = xs.[''i]"

private def sliced := direct.replace "xs.[''i]" "let part = xs.[''i .. ''w] in part.[0]"

private def callee := "
val offset : forall 'a ''i ''n. ''n >= 1 => vector 'a (''i + ''n) -> vector bool ''i -> 'a
let offset xs pos = xs.[''i]"

private def caller := direct.replace "xs.[''i]" "offset xs pos"

private def checks := "
assert first : pick [|false;true|] ([||] : vector bool 0)
assert second : pick [|false;true|] [|false|]
assert other : pick [|true;false;true|] [|false;true|]"

private def scaled := "
val pick : forall 'a ''i ''n. ''n >= ''i + 1 =>
  vector 'a (2 * ''n) -> vector bool ''i -> 'a
let pick xs pos = xs.[2 * ''i + 1]
assert fourth : pick [|false;true;false;true|] [|false|]"

private def nonempty := "
val pick : forall 'a ''w ''n. ''w >= ''n, ''n >= 1 => vector 'a ''w -> vector bool ''n -> 'a
let pick xs pos = xs.[0]
assert first : pick [|true;false|] [|false|]"

-- Both orientations of the derived width equality are needed to reuse
-- the same sized constructor at the result type.
private def nominal := "
type packet ''i 'a = Packet of vector 'a ''i
val forward : forall 'a ''i ''j ''k. ''i = ''j, ''j = ''k => packet ''i 'a -> packet ''k 'a
let forward p = p
let view (p : packet 1 bool) = match p with Packet xs -> xs.[0] end
assert value : view (forward (Packet [|true|]))"

private def cases : List (String × String × Bool × Except String (List Bool)) :=
  let values := [false, true, true]
  [("nonempty", nonempty, true, .ok [true]),
   ("nominalEquality", nominal, true, .ok [true]),
   ("weakNominal", nominal.replace "''i = ''j" "''i >= ''j", false, .error "size equality"),
   ("sumIndex", direct ++ checks, false, .ok values),
   ("sumSlice", sliced ++ checks, false, .ok values),
   ("sumCall", callee ++ caller ++ checks, false, .ok values),
   ("scaledIndex", scaled, false, .ok [true]),
   ("weakSum", direct.replace "''n >= 1" "''n >= 0", false, .error "strict index"),
   ("looseSum", sliced.replace "''w = ''i + ''n" "''w >= ''i + ''n", false, .error "slice width"),
   ("weakCall", callee ++ caller.replace "''n >= 1" "''n >= 0", false, .error "instance constraints"),
   ("scaledEnd", scaled.replace "2 * ''i + 1" "2 * ''i + 2", false, .error "strict index")]

private def run (t : Surface.Target) (s : String) : Check (List Bool) :=
  (Standard.linkSources t [("demo.lem", s)]).map fun d => d.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t => cases.all fun (_, src, _, expected) =>
  match run t src, expected with
  | .ok xs, .ok ys => xs == ys
  | .error d, .error reason => d.message.contains reason
  | _, _ => false

/-- Pinned identity-backend expectations and actual Standard acceptance. -/
public def referenceCases : List (String × String × Bool × Bool) :=
  cases.map fun (name, src, upstream, _) => (name, src, upstream, (run .hol src).isOk)

-- The callee has no independent observation of its second length.
-- Its hidden argument is the symbolic difference in the caller's scope.
private def continued (t : Surface.Target) : Check (List Bool) :=
  (Standard.linkSources t [("offset.lem", callee)]).bind fun lib =>
    let client := "open import Offset\n" ++ caller ++ checks
    (Standard.linkAfter lib [("client.lem", client)]).map fun d => d.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t => (continued t).toOption == some [false, true, true]

end Silmaril.Logic.Lem.Numeric.Adapter.Standard.Tests
