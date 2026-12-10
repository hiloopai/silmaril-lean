module

import Silmaril.Logic.Lem.Library.Strings.Source.Defs
import Silmaril.Logic.Lem.Library.Numbers.Decimal.Defs
meta import Silmaril.Logic.Lem.Library.Numbers.Decimal.Defs
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Parsed byte literals in standalone, list and string patterns

The digit definition and both sign patterns are from Lem 3802cb0,
library/num_extra.lem, lines 27–60. See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Pattern.Character.Tests
open Core Elaboration Library

private def run (ss : Sources) (client : String) (t : Surface.Target) : Check (List Bool) :=
  (Standard.linkSources t ss).bind fun base =>
  (Standard.linkAfter base [("client.lem", client)]).map fun d => d.development.claims.map Claim.run

private def both (ss : Sources) (src : String) (bs : List Bool) :=
  [Surface.Target.hol, .isabelle].all fun t => (run ss src t).toOption == some bs

private def singles := "let test = function
    #'\\x2D' -> true | #'-' -> false | #'\\000' -> true | #'\\xFF' -> true | _ -> false end
  assert dash : test #'-'
  assert null : test #'\\x00'
  assert high : test #'\\255'
  assert other : test #'A'"

#guard both [] singles [true, true, true, false]

private def lists := "let dash x = match x with #'-' :: ds -> true | ds -> false end
  assert hit : dash [#'-'; #'2']
  assert miss : dash [#'2'; #'-']
  assert empty : dash []"

#guard both [] lists [true, false, false]

private def sources {ss : Sources} (_ : Shallow.Parsed ss) := ss

private def strings : Sources :=
  (sources Strings.Source.files).map fun (k, src) =>
    if k == "string.lem" then
      (k, src ++ "\ndeclare pattern_match exhaustive string = [ empty_string; cons_string ] string_case")
    else (k, src)

private def signs := "open import String
val sign : string -> bool
let ~{ocaml;hol} sign s = match String.toCharList s with
  | #'-' :: ds -> match ds with [] -> false | _ :: _ -> true end
  | ds -> false
end
let {hol} sign s = match s with
  | cons_string #'-' s' -> match s' with empty_string -> false | cons_string _ _ -> true end
  | _ -> false
end
assert n : sign \"-42\" assert p : sign \"42\" assert bare : sign \"-\" assert empty : sign \"\""

#guard both strings signs [true, false, false, false]

private def rejects (ss : Sources) (src : String) :=
  (parseSources [("client.lem", src)]).isOk &&
    [Surface.Target.hol, .isabelle].all fun t => !(run ss src t).isOk

#guard rejects [] "val f : bool -> bool let f = function #'0' -> true | _ -> false end"
#guard rejects [] "val f : char -> bool let f = function #'\\256' -> true | _ -> false end"
#guard rejects [] "val f : char -> bool let f = function #'0' -> true end"
#guard rejects [] "val f : list char -> bool let f = function #'-' :: _ -> true | [] -> false end"
#guard rejects strings "open import String
  val f : string -> bool
  let f = function cons_string #'-' _ -> true | empty_string -> false end"

private def digits := "open import Num Assert_extra
val integerOfChar : char -> integer

let integerOfChar = function
  | #'0' -> 0
  | #'1' -> 1
  | #'2' -> 2
  | #'3' -> 3
  | #'4' -> 4
  | #'5' -> 5
  | #'6' -> 6
  | #'7' -> 7
  | #'8' -> 8
  | #'9' -> 9
  | _ -> failwith \"integerOfChar: unexpected character\"
end"

private def num : Sources := [
  ("assert_extra.lem", "val failwith : forall 'a. string -> 'a"),
  ("num.lem", "type integer
    class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
    val integerFromNumeral : numeral -> integer
    instance (Numeral integer) let fromNumeral n = integerFromNumeral n end"),
  ("num_extra.lem", digits)]

-- Compare the linked function, including the chosen scalar failure value, to
-- the existing independent decimal specification at every byte.
private def allBytes (t : Surface.Target) : Check Bool :=
  (Standard.linkSources t num).bind fun d => do
    let u ← d.development.exported ⟨⟨default, "Num_extra"⟩, [⟨default, "integerOfChar"⟩]⟩
      (.arr Scalar.char Scalar.integer)
    let eq := d.development.files.extension.types_eq.trans d.prepared.scalars.eq_types.symm
    let f : UInt8 → Int := @Term.value _ (Scalar.types d.prepared.types) _ _
      (d.development.world.runtimeAt eq) u.term Fin.elim0
    return (List.range 256).all fun k => f k.toUInt8 == Numbers.Decimal.ofChar 0 k.toUInt8

#guard [Surface.Target.hol, .isabelle].all fun t => (allBytes t).toOption == some true

end Silmaril.Logic.Lem.Pattern.Character.Tests
