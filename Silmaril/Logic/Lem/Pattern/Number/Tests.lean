module

import Silmaril.Logic.Lem.Pattern.Number.Examples.Defs
meta import Silmaril.Logic.Lem.Pattern.Number.Examples.Defs

/-! # Dictionary selection, scope and coverage for numeric patterns -/

namespace Silmaril.Logic.Lem.Pattern.Number.Tests
open Core Elaboration

private def text (i : Fin 3) := (Examples.sources.val[i.val]'(by exact i.isLt)).source

private def imports (num : String) : Sources := [("basic_classes.lem", text 0), ("num.lem", num)]

private def both (test : Surface.Target → Bool) := [Surface.Target.hol, .isabelle].all test

private def refuses (num client : String) := both fun t =>
  (parseSources [("offset.lem", client)]).isOk &&
    match Standard.linkSources t (imports num) with
    | .ok lib => !(Standard.linkAfter lib [("offset.lem", client)]).isOk
    | .error _ => false

-- A matching carrier and the three primitive names alone do not authorize a pattern.
#guard ["Numeral", "Ord", "NumMinus"].all fun cls =>
  let num := String.intercalate "\n" ((text 1).splitOn "\n" |>.filter
    (fun line => !line.startsWith ("instance (" ++ cls ++ " ")))
  refuses num (text 2) && refuses num "open import Num let f (v : int32) = match v with x + 0 -> x end"

#guard refuses (text 1) "open import Num let f (v : int32) = match v with x + 7 -> x end"
#guard refuses (text 1)
  "open import Num let f (v : int32 * int32) = match v with (x + 7, x) -> x | (x, _) -> x end"

-- The same three classes can act on an unrelated carrier. Subtraction
-- returns its second argument, making the order of both operands observable.
private def other := "open import Basic_classes Num
instance (Numeral bool) let fromNumeral n = false end
instance (Ord bool) let (<=) a b = b end
instance (NumMinus bool) let (-) a b = b end
val pick : bool -> bool
let pick v = match v with v + 7 -> v | _ -> true end
assert hit : pick true
assert miss : pick false"

#guard both fun t =>
  ((Standard.linkSources t (imports (text 1) ++ [("other.lem", other)])).map
    (fun d => d.development.claims.map Claim.run)).toOption == some [false, true]

-- A preceding, unopened factory replaces the order. A subsequent one
-- cannot change an already installed function in the source runtime.
private def replacement := ("other.lem", "open import Num Basic_classes
  instance (Ord int32) let (<=) a b = false end")

private def result (t : Surface.Target) (preceding : Bool) : Option (BitVec 32) :=
  let client := ("offset.lem", text 2)
  let tail := if preceding then [replacement, client] else [client, replacement]
  (Standard.linkSources t (imports (text 1) ++ tail)).toOption.bind fun d => do
    let v ← Shallow.value? d.development ["Offset", "priority"] Examples.sig
    let run : BitVec 32 → BitVec 32 :=
      cast (congrArg (fun D => @Val 0 D Fin.elim0 Examples.sig.body)
        d.prepared.rationals.eq_types.symm) (v.apply Fin.elim0)
    return run 16#32

#guard both fun t => result t true == some 16#32 && result t false == some 1#32

end Silmaril.Logic.Lem.Pattern.Number.Tests
