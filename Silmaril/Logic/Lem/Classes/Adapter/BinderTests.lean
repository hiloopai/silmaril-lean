module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Sugar.Adapter.Hints
meta import Silmaril.Logic.Lem.Sugar.Adapter.Hints

/-! # Frozen source schemes under nested logical binders

The claim and the constrained definitions come from reMs Lem 3802cb04,
sorting.lem:26–57 and list.lem:816–824 (NOTICES/Lem/LICENSE). The
helper bodies here isolate typing from recursive list operations.
-/

namespace Silmaril.Logic.Lem.Classes.Adapter.BinderTests
open Elaboration

private def eq := "
class (Eq 'a) val (=) : 'a -> 'a -> bool end
instance (Eq bool) let (=) x y = if x then y else if y then false else true end
val (-->) : bool -> bool -> bool
let (-->) x y = if x then y else true
"

private def lists := "
open import Basic_classes
val elemBy : forall 'a. ('a -> 'a -> bool) -> 'a -> list 'a -> bool
let elemBy eq x ys = match ys with [] -> false | y::_ -> eq x y end
val elem [`member`] : forall 'a. Eq 'a => 'a -> list 'a -> bool
let elem = elemBy (=)
let implied = elemBy (=)
"

private def order := "
open import Basic_classes List
module L = List
val isPermutation : forall 'a. Eq 'a => list 'a -> list 'a -> bool
val isPermutationBy : forall 'a. ('a -> 'a -> bool) -> list 'a -> list 'a -> bool
let isPermutationBy eq l1 l2 = true
let inline isPermutation = isPermutationBy (=)
lemma isPermutation_1 : (forall l. isPermutation l l)
"

private def claim := "lemma isPermutation_5 : (forall l1 l2. isPermutation l1 l2 --> (forall x. elem x l1 = elem x l2))"

private def files (clause : String) :=
  [("basic_classes.lem", eq), ("list.lem", lists), ("sorting.lem", order ++ clause)]

private def finite := "
assert equal : forall (x MEM [true; false]). elem x [true] = L.member x [true]
assert unequal : forall (x MEM [true; false]). elem x [true] = L.member x [false]
"

private def suggest {w} (c : Obligation w) (rhs : Core.Ty 2) (text : String) :
    Option (List (Option (Core.Ty 2))) := do
  let f ← (Surface.parseFileNamed "probe.lem" ("lemma p: " ++ text)).toOption
  let [⟨_, .claim _ _ _ e⟩] := f.decls | none
  let Γ : Core.Ctx 2 2 := fun i => .list (if i.val == 0 then .param 0 else rhs)
  return Sugar.Adapter.binderTypes c.origin c.scope ["a","b"] ["l1","l2"] Γ e none none (fun _ => none)

private def test (t : Surface.Target) : Bool :=
  match Standard.linkSources t (files "") with
  | .error _ => false
  | .ok d => Id.run do
    let some c := d.development.obligations.getLast? | return false
    let a : Core.Ty 2 := .param 0
    let b : Core.Ty 2 := .param 1
    let body := "forall x. elem x l1 = elem x l2"
    let cases := [
      (a, body, [some a]),
      (a, "exists x. L.member x l1 = List.elem x l2", [some a]),
      (a, "forall x. implied x l1 = implied x l2", [some a]),
      (b, "forall x y. elem x l1 = L.member y l2", [some a, some b]),
      (b, "forall elem. elem = true", [some .bool]),
      (a, "forall x. elem x l1 --> (exists elem. elem = true)", [some a]),
      (b, body, []),
      (a, "forall elem. elem elem", [])]
    for (ty, src, want) in cases do
      unless suggest c ty src == some want do return false
    let .ok f := Standard.linkSources t (files finite) | return false
    unless f.development.claims.map Claim.run == [true, false] do return false
    -- The default executable model cannot supply full quantifiers.
    match Standard.linkSources t (files claim) with
    | .ok _ => return false
    | .error e => return e.message == "full quantification is unavailable at this type"

#guard [Surface.Target.hol, .isabelle].all test

end Silmaril.Logic.Lem.Classes.Adapter.BinderTests
