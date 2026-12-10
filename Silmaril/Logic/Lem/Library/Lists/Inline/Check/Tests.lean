module

import Silmaril.Logic.Lem.Library.Lists.Tests
import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Thms
import Silmaril.Logic.Lem.Pattern.Linker.Defs
meta import Silmaril.Logic.Lem.Library.Lists.Tests
meta import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Thms
meta import Silmaril.Logic.Lem.Pattern.Linker.Defs

/-! # Automatic list inline equations in the common Lem file linker -/

namespace Silmaril.Logic.Lem.Library.Lists.Inline.Check.Tests
open Core Elaboration

-- Excerpts from tuple.lem, bool.lem and list.lem at
-- 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE.
private def tuple := "val fst : forall 'a 'b. 'a * 'b -> 'a
let fst (v1, v2) = v1
val snd : forall 'a 'b. 'a * 'b -> 'b
let snd (v1, v2) = v2"

private def neg := "val not : bool -> bool
let not b = match b with | true -> false | false -> true end"

private def partitionClauses := "
val partition : forall 'a. ('a -> bool) -> list 'a -> list 'a * list 'a
let partition P l = (filter P l, filter (fun x -> not (P x)) l)
val reversePartition : forall 'a. ('a -> bool) -> list 'a -> list 'a * list 'a
let reversePartition P l = partition P (reverse l)
"

private def parts := "
val take : forall 'a. nat -> list 'a -> list 'a
let take n l = fst (splitAt n l)
val drop : forall 'a. nat -> list 'a -> list 'a
let drop n l = snd (splitAt n l)
"

-- A distinct function to test the generality of the take/drop proof.
-- It is deliberately different from the library's numeric splitAtAcc.
private def fixture := "
val splitAt : forall 'a. nat -> list 'a -> (list 'a * list 'a)
let splitAt n l = (l, reverse l)
"

private def inlineRA := "let inline {isabelle} reverseAppend l1 l2 = ((reverse l1) ++ l2)"
private def inlinePart := "let inline {hol} partition P l = reversePartition P (reverse l)"
private def inlineSplit := "let inline {hol} splitAt n xs = (take n xs, drop n xs)"

private def client := "open import List
let always (x : bool) = true
let acc = reverseAppend [true; false] [true; true]
let pos = partition always [true; false; false]
let cut (n : nat) = splitAt n [false; true]"

private def sources (src : String) : Sources :=
  [("tuple.lem", tuple), ("bool.lem", neg), ("list.lem", "open import Tuple Bool\n" ++ src),
   ("client.lem", client)]

private def input (on : Bool) :=
  String.intercalate "\n" [Recursion.Spine.Tests.library, Lists.Tests.directives,
    if on then inlineRA else "", partitionClauses, if on then inlinePart else "",
    fixture, parts, if on then inlineSplit else ""]

private def results {t reg w fs} (b : Build t reg w fs) : Elaboration.Check Bool := do
  let l := Ty.list (.bool : Ty 0)
  let (a : List Bool) ← Recursion.Spine.Tests.readValue b "acc" l
  let (p : List Bool × List Bool) ← Recursion.Spine.Tests.readValue b "pos" (l.prod l)
  let (f : Nat → List Bool × List Bool) ← Recursion.Spine.Tests.readValue b "cut" (.arr .nat (l.prod l))
  return a == [false, true, true, true] && p == ([true, false, false], []) &&
    f 123 == ([false, true], [true, false])

private def run (t : Surface.Target) (text : String) : Elaboration.Check Bool := do
  let dirs : Adapter (Directives.Linker.rules t) TypeModel.unit := fun _ inc =>
    Directives.Linker.hooks inc verify
  let lists := (Lists.adapter t TypeModel.unit).combine (Recursion.Source.adapter t _) rfl
  let a := lists.combine ((Pattern.Linker.adapter t _).combine dirs rfl) rfl
  (linkSourcesWith _ _ a.hooks (sources text)).bind (fun b => results b.development)

#guard [Surface.Target.hol, .isabelle].all fun t => [true, false].all fun on =>
  (run t (input on)).toOption == some true

private def refuses (t : Surface.Target) (before after : String) : Bool :=
  match run t ((input true).replace before after) with
  | .error e => e.message.contains "no checked equation"
  | .ok _ => false

#guard refuses .isabelle "((reverse l1) ++ l2)" "((reverse l2) ++ l1)"
#guard refuses .isabelle "reverse l = reverseAppend l []" "reverse l = l"
#guard refuses .isabelle "x :: (xs' ++ ys)" "xs' ++ ys"
#guard refuses .hol "reversePartition P l = partition P (reverse l)" "reversePartition P l = partition P l"
#guard refuses .hol "drop n l = snd (splitAt n l)" "drop n l = fst (splitAt n l)"

end Silmaril.Logic.Lem.Library.Lists.Inline.Check.Tests
