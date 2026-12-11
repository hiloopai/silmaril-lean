module

import Silmaril.Logic.Lem.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

namespace Silmaril.Logic.Lem.Standard.LocalMatch.Tests
open scoped Shallow

private def sample := "type box = <| elems : list bool |>
type test =
   One of (bool * ((box * bool * bool) -> bool -> bool))
 | Two of (bool * ((box * bool * bool) -> (bool * bool) -> bool))
let used (u,b,_) = if b then u.elems else [false]
let call f x = f x
let runMatch p (u,v,w) a =
  let one g =
    match g with
      One (_name,f) -> f (u,v,w) a
    | Two (_name,f) -> exists (b MEM u.elems). f (u,v,w) (a,b)
    end in
  call one p
let across xs take =
  forall (x MEM xs). match x with
    One (b,_) -> take b
  | Two (b,_) -> b
  end"

private def client := "open import Sample
val useFirst : (box * bool * bool) -> bool -> bool
let useFirst (u,v,w) a = if a then v else w
val useLast : (box * bool * bool) -> (bool * bool) -> bool
let useLast (u,v,w) (a,b) = b
let p = One (false,useFirst)
let q = Two (true,useLast)
let input = (<| elems = [false;true] |>, false, true)
let bag = <| elems = [true] |>
let fromList = used (bag,true,[false])
let fromBool = used (bag,false,true)
assert first : runMatch p input true
assert second : runMatch q input false
assert quantified : across [p;q] (fun b -> b)
assert listSlot : exists (x MEM fromList). x
assert boolSlot : exists (x MEM fromBool). x"

private def observe (t : Surface.Target) : Elaboration.Check (List Bool) :=
  (linkSources t [("sample.lem", sample)]).bind fun b =>
    (linkAfter b [("use.lem", client)]).map fun z => z.development.claims.map Elaboration.Claim.run

#guard (observe .hol).toOption == some [false, true, false, true, false]
#guard (observe .isabelle).toOption == some [false, true, false, true, false]

-- One wrong grouping with the same lowered carrier. Then an inconsistent
-- argument type, an unknown field and a match lacking one constructor.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  [sample.replace "f (u,v,w) a" "f (u,(v,w)) a", sample.replace "(a,b)" "(a,u)",
   sample.replace "u.elems" "u.missing", sample.replace "| Two (b,_) -> b" ""].all fun src =>
    !(linkSources t [("sample.lem", src)]).isOk

-- The unused second parameter stays polymorphic. Only the returned
-- labels and the record projection constrain the element type.
private def labels := "type event = <| flag : bool |>
  let rows e x = let b = e.flag in [(\"hb\", b); (\"vse\", b)]
  let entry = <| flag = true |>
  let read rs = match rs with
    _ :: (\"vse\", b) :: _ -> b | _ -> false end
  assert hit : read (rows entry false)
  assert useList : read (rows entry [true])
  assert miss : read [(\"vse\", true); (\"hb\",true)]"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let run := fun src => (linkSources t [("trace.lem",src)]).map fun b =>
    b.development.claims.map Elaboration.Claim.run
  (run labels).toOption == some [true,true,false] &&
    !(run (labels.replace "(\"hb\", b)" "(true, b)")).isOk &&
    !(run (labels ++ "\nlet partialRow (e,x,_::(\"vse\",b)::_) = if e.flag then b else x")).isOk

private def small := lem_files% ["p.lem" => "let gate (a,b) x =
  let f t = match t with true -> if a then b else false | false -> false end in
  f x
  assert yes : gate (true,true) true"]
private def linked := lem_standard% small .hol
private def use := lem_export% linked.development ["P","gate"]
  ⟨0, .arr (.prod .bool .bool) (.arr .bool .bool)⟩

example (a b x : Bool) : use.apply Fin.elim0 (a,b) x = (x && a && b) := by
  cases a <;> cases b <;> cases x <;> lem_rfl

private def yes := Shallow.namedClaim linked.development ["P","yes"] (by lem_rfl)
private theorem holds : yes.Holds := by lem_rfl

attribute [local irreducible] linked yes

example (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj linked.signature).Entails ∅
      (HOL4.FromLem.Family.sentence V (Development.assertion yes.claim)) :=
  (Development.native_target_iff yes ((Development.toHOL4 V).ρ.app _)
    (Development.hol4_expansive V _)).mp holds

example : (Development.isabelle.I.obj linked.signature).Entails ∅
    (ToIsabelle.translate (Development.assertion yes.claim)) :=
  (Development.native_target_iff yes (Development.toIsabelle.ρ.app _)
    (Development.isabelle_expansive _)).mp holds

end Silmaril.Logic.Lem.Standard.LocalMatch.Tests
