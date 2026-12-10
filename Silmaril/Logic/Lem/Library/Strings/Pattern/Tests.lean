module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Exhaustive byte and option patterns and type-only Transform declarations

Excerpts from Lem 3802cb0, library/{list,maybe,string,transform}.lem.
See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Library.Strings.Patterns.Tests
open Elaboration

private def stringFile := "open import List
val toCharList : string -> list char
val toString : list char -> string
val string_case : forall 'a. string -> 'a -> (char -> string -> 'a) -> 'a
let string_case s c_empty c_cons =
  match (toCharList s) with
    | [] -> c_empty
    | c :: cs -> c_cons c (toString cs)
  end
val empty_string : string
let inline empty_string = \"\"
val cons_string : char -> string -> string
let inline cons_string c s = toString (c :: toCharList s)
declare pattern_match exhaustive string = [ empty_string; cons_string ] string_case"

private def files (s : String) : Sources :=
  [("list.lem", "val (::) : forall 'a. 'a -> list 'a -> list 'a"), ("string.lem", s)]

private def both (f : Surface.Target → Bool) := f .hol && f .isabelle

private def claims (t : Surface.Target) (ss : Sources) (client : String) : Option (List Bool) := do
  let .ok old := Standard.linkSources t ss | none
  let .ok d := Standard.linkAfter old [("client.lem", client)] | none
  return d.development.claims.map (·.run)

#guard both fun t => claims t (files stringFile) "import String
val two : string -> bool
let two s = match s with
 | String.empty_string -> false
 | String.cons_string _ String.empty_string -> false
 | String.cons_string _ (String.cons_string _ _) -> true
end
assert zero : two \"\"
assert byte : two (String.toString [#'\\xFF'])
assert utf8 : two \"é\"" == some [false, false, true]

private def rejected (ss : Sources) :=
  (parseSources ss).isOk && both fun t => !(Standard.linkSources t ss).isOk

#guard rejected (files stringFile ++ [("client.lem", "open import String
val partial : string -> bool
let partial s = match s with empty_string -> true end")])
#guard rejected (files (stringFile.replace "toString (c :: toCharList s)" "s"))
#guard rejected (files (stringFile.replace "empty_string; cons_string" "cons_string; empty_string"))
#guard rejected (("shadow.lem", "val toCharList : string -> list char let toCharList s = []") ::
  files (stringFile.replace "val cons_string" "open import Shadow val cons_string"))

private def transform := "open import Maybe
type num = nat
val tc : forall 'a. set ('a * 'a) -> set ('a * 'a)
declare lem target_rep function tc = `Relation.transitiveClosure`
type option 'a = maybe 'a
let lem_transform None = Nothing
let lem_transform Some = Just
declare pattern_match exhaustive maybe 'a = [ None; Some ; ]
val (land) : num -> num -> num
val (lor) : num -> num -> num
val (lxor) : num -> num -> num
val lnot : num -> num
val (lsl) : num -> num -> num
val (lsr) : num -> num -> num
val (asr) : num -> num -> num"

private def aliases (s : String) : Sources :=
  [("maybe.lem", "type maybe 'a = Nothing | Just of 'a"), ("transform.lem", s)]

#guard both fun t => claims t (aliases transform) "open import Transform
assert nested : match Some (Some true) with
  None -> false | Some None -> false | Some (Some b) -> b end" == some [true]

#guard both fun t => match Standard.linkSources t (aliases transform) with
  | .error _ => false
  | .ok d => d.development.separated && d.development.exports.unavailable.length == 8 &&
    d.development.exports.unavailable.all fun (k, sig) => Transform.unavailable? t k == some sig.scheme

#guard rejected (aliases (transform.replace "Some = Just" "Some x = Nothing"))
#guard rejected (aliases (transform.replace "lnot : num -> num" "lnot : bool -> bool"))
#guard rejected (aliases transform ++ [("client.lem", "import Transform let bad = Transform.lnot")])
#guard rejected (aliases transform ++ [("client.lem", "open import Transform let bad = tc")])

end Silmaril.Logic.Lem.Library.Strings.Patterns.Tests
