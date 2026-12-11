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

-- Pinned Lem tests/backends/pats3.lem, lines 314–323 (NOTICES/Lem/LICENSE).
-- Only the scrutinee carries a type. The offset in the first row would
-- suggest the distinct builtin nat if the ascription were ignored.
private def test61a := "let test61a x =
  match (x:natural) with
    | n + 50 -> \"50 <= x\"
    | 40 -> \"x = 40\"
    | n + 31 -> \"x <> 40 && 31 <= x < 50\"
    | 29 -> \"x = 29\"
    | n + 30 -> \"x = 30\"
    | 4 -> \"x = 4\"
    | _ -> \"x <> 4 && x <> 29 && x < 30\"
  end"

private def interval (x : Nat) : String :=
  if x < 30 then
    if x == 4 then "x = 4" else if x == 29 then "x = 29" else "x <> 4 && x <> 29 && x < 30"
  else if x == 30 then "x = 30"
  else if x == 40 then "x = 40"
  else if x < 50 then "x <> 40 && 31 <= x < 50"
  else "50 <= x"

private def observations (target : Surface.Target) : Bool := Id.run do
  let ss := [("num.lem", numbers)]
  let cs := [("pats3.lem", "open import Num\n" ++ test61a)]
  let path : Surface.Path := ⟨⟨default, "Pats3"⟩, [⟨default, "test61a"⟩]⟩
  let .ok lib := Standard.linkSources target ss | return false
  for res in [Standard.linkSources target (ss ++ cs), Standard.linkAfter lib cs] do
    let .ok q := res | return false
    let d := q.development
    let .ok u := d.exported path (.arr Library.Scalar.natural Library.Scalar.string) | return false
    if (d.exported path (.arr .nat Library.Scalar.string)).isOk then return false
    let h := d.files.extension.types_eq.trans q.prepared.scalars.eq_types.symm
    let f : Nat → List UInt8 := @Core.Term.value _ (Library.Scalar.types q.prepared.types) _ _
      (d.world.runtimeAt h) u.term Fin.elim0
    unless (List.range 64 ++ [2^80]).all (fun x => f x == (interval x).toUTF8.data.toList) do return false
  return true

#guard [Surface.Target.hol, .isabelle].all observations

-- Read a local module alias. Inconsistent types, unsupported
-- offset carriers and genuinely uncovered inputs must still fail.
#guard both "module T = Num let f x = match ((x : T.natural)) with n + 1 -> true | 0 -> false end
  assert one : f 1 assert zero : f 0" [true, false]
#guard rejects (test61a.replace "test61a x" "test61a (x : nat)")
#guard rejects (test61a.replace "x:natural" "x:integer")
#guard rejects "let f x = match (x : natural) with n + 2 -> true | 0 -> false end"

end Silmaril.Logic.Lem.Pattern.NominalNat.Tests
