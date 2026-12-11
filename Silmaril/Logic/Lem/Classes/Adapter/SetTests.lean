module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Inference for constrained comparisons of nominal set literals

The three filter claims are from reMs Lem 3802cb04, set.lem:354–356
(NOTICES/Lem/LICENSE). The executable fixture uses substitute bodies.
The false equality result distinguishes the chosen dictionary.
-/

namespace Silmaril.Logic.Lem.Classes.Adapter.SetTests
open Elaboration

private def classes := "
class (Eq 'a) val (=) : 'a -> 'a -> bool end
type ordering = LT | EQ | GT
class (SetType 'a) val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering end
instance (SetType nat) let setElemCompare x y = EQ end
instance forall 'a. SetType 'a => (Eq (set 'a)) let (=) x y = false end
"

private def numbers := "
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
val natGreater : nat -> nat -> bool
class (Ord 'a) val (>) : 'a -> 'a -> bool end
instance (Ord nat) let (>) = natGreater end
"

private def filter := "
open import Basic_classes Num
val filter : forall 'a. SetType 'a => ('a -> bool) -> set 'a -> set 'a
let filter p s = s
val tagged : forall 'a. Eq 'a => 'a -> 'a
let tagged x = x
"

private def checks := "
assert filter_1: (filter (fun n -> (n > 2)) {(1:nat);2;3;4} = {3;4})
assert filter_2: (filter (fun n -> n > (2:nat)) {} = {})
assert other: {} = {(1:nat)}
assert late: {1} = {2;(3:nat)}
"

private def files (clause : String) :=
  [("basic_classes.lem", classes), ("num.lem", numbers), ("client.lem", filter ++ clause)]

private def inputs {w} (c : Obligation w) (body : String) :
    Option (List (Core.Ty 1) × List String) := do
  let f ← (Surface.parseFileNamed "probe.lem" ("lemma p: " ++ body)).toOption
  let [⟨_, .claim _ _ _ e⟩] := f.decls | none
  let (bs, body) ← leadingUniversal e.val
  let d ← universalInputs c.origin c.scope 256 ⟨e.span, .quant true bs body⟩
  guard (d.params.length == 1)
  let σ := fun (_ : Fin d.params.length) => Core.Ty.param (0 : Fin 1)
  let qs ← d.extra σ
  return (d.types.map (Core.Ty.subst σ), qs.map Prod.fst)

private def test (t : Surface.Target) : Bool :=
  match Standard.linkSources t (files checks) with
  | .error _ => false
  | .ok d => Id.run do
    let some c := d.development.obligations.getLast? | return false
    let a : Core.Ty 1 := .param 0
    let set := "#dictionary:13:Basic_classes7:SetType:0"
    let eq := "#dictionary:13:Basic_classes2:Eq:0"
    unless inputs c "(forall P. (filter P {}) = {})" == some ([a.arr .bool], [set, set]) do return false
    unless inputs c "forall x. {tagged x; tagged x} = {}" == some ([a], [set, eq, eq]) do return false
    unless d.development.claims.map Claim.run == [false, false, false, false] do return false
    let bad := ["{} = {}", "{1} = {2}", "{1;false} = {(2:nat)}", "{(1:nat)} = [2]",
      "{(1:nat)} = {(false:nat)}", "{} = {false}", "{missing} = {(1:nat)}"]
    return bad.all fun body => !(Standard.linkSources t (files ("assert bad : " ++ body))).isOk

#guard [Surface.Target.hol, .isabelle].all test

end Silmaril.Logic.Lem.Classes.Adapter.SetTests
