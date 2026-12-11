module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Tests
import Silmaril.Logic.Lem.Recursion.Source.Tests
import Silmaril.Logic.Lem.Recursion.Spine.Partition.Input
meta import Silmaril.Logic.Lem.Recursion.Spine.Partition.Input
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Recursion.Spine.Tests
meta import Silmaril.Logic.Lem.Recursion.Source.Tests

/-! # Recursive library clients through the standard Lem file linker -/

namespace Silmaril.Logic.Lem.Recursion.Source.StandardTests

open Elaboration (Sources Check)

/-- Only the three required natural-number instances are installed. -/
@[expose] public def numbers := "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
val natAdd : nat -> nat -> nat
val natLess : nat -> nat -> bool
class (NumAdd 'a) val (+) : 'a -> 'a -> 'a end
instance (NumAdd nat) let (+) = natAdd end
class (Ord 'a) val (<) : 'a -> 'a -> bool end
instance (Ord nat) let (<) = natLess end"

-- Excerpts at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
-- See NOTICES/Lem/LICENSE. The recursive bodies retain upstream shadowing.
private def lists := Spine.Tests.library ++ "
val count_map : forall 'a 'b. ('a -> 'b) -> list 'a -> nat -> list 'b
let rec count_map f l ctr =
  match l with
  | []       -> []
  | hd :: tl -> f hd ::
    (if ctr < 5000 then count_map f tl (ctr + 1)
    else map_tr [] f tl)
  end

val map : forall 'a 'b. ('a -> 'b) -> list 'a -> list 'b
let map f l = count_map f l 0

declare termination_argument map = automatic

val splitWhile_tr : forall 'a. ('a -> bool) -> list 'a -> list 'a -> (list 'a * list 'a)
let rec splitWhile_tr p xs acc = match xs with
  | []    ->
    (reverse acc, [])
  | x::xs ->
    if p x then
      splitWhile_tr p xs (x::acc)
    else
      (reverse acc, x::xs)
end

declare termination_argument splitWhile_tr = automatic

val splitWhile : forall 'a. ('a -> bool) -> list 'a -> (list 'a * list 'a)
let splitWhile p xs = splitWhile_tr p xs []

val find : forall 'a. ('a -> bool) -> list 'a -> maybe 'a (* previously not of maybe type *)
let rec find P l = match l with
  | []      -> Nothing
  | x :: xs -> if P x then Just x else find P xs
end
declare termination_argument find = automatic

val unzip: forall 'a 'b. list ('a * 'b) -> (list 'a * list 'b)
let rec unzip l = match l with
  | [] -> ([], [])
  | (x, y) :: xys -> let (xs, ys) = unzip xys in (x :: xs, y :: ys)
end
declare termination_argument unzip = automatic

val mapMaybe : forall 'a 'b. ('a -> maybe 'b) -> list 'a -> list 'b
let rec mapMaybe f xs =
  match xs with
  | [] -> []
  | x::xs ->
      match f x with
      | Nothing -> mapMaybe f xs
      | Just y -> y :: (mapMaybe f xs)
      end
  end"

private def either := Spine.Partition.excerpt

@[expose] public def batch (ls ei client : String) : Sources :=
  [("client.lem", "open import Num List Maybe Either\n" ++ client),
   ("either.lem", ei),
   ("list.lem", "open import Num Maybe\n" ++ ls),
   ("maybe.lem", "type maybe 'a = Nothing | Just of 'a"),
   ("num.lem", numbers)]

/-- Allow a client to supply just the functions from Either. -/
@[expose] public def sources (ls ei client : String) : Sources :=
  batch ls ("open import List\ntype either 'a 'b = Left of 'a | Right of 'b\n" ++ ei) client

private def client := "let wrap (x : bool) = [x]
let id (b : bool) = b
let arg = [true; false; true]
let r = count_map wrap arg 4999
let s = map wrap arg
let before = splitWhile id arg
let after = splitWhile_tr id arg [false; true]
val unbox : maybe bool -> maybe bool
let unbox x = x
let someValues = mapMaybe unbox [Just false; Nothing; Just true]
let pairs = unzip [(true, [false]); (false, [true])]
let items = [Left true; Right [false]; Right [true]; Left false]
let both = partitionEither items
let repeats = partitionEither (items ++ items)
val seen : list bool -> bool
let seen xs = match find id xs with Nothing -> false | Just b -> b end
assert absent : seen [false]
assert present : seen arg"

private def checks {t reg w fs} (b : Elaboration.Build t reg w fs) : Check Bool := do
  let L := Core.Ty.list (Core.Ty.bool (n := 0))
  let read := Spine.Tests.readValue b
  let (r : List (List Bool)) ← read "r" (.list L)
  let (s : List (List Bool)) ← read "s" (.list L)
  let (left : List Bool × List Bool) ← read "before" (.prod L L)
  let (right : List Bool × List Bool) ← read "after" (.prod L L)
  let (kept : List Bool) ← read "someValues" L
  let (pairs : List Bool × List (List Bool)) ← read "pairs" (.prod L (.list L))
  let (parts : List Bool × List (List Bool)) ← read "both" (.prod L (.list L))
  let (twice : List Bool × List (List Bool)) ← read "repeats" (.prod L (.list L))
  return r == [[true], [false], [true]] && s == r &&
    left == ([true], [false, true]) && right == ([true, false, true], [false, true]) &&
    kept == [false, true] && pairs == parts && parts == ([true, false], [[false], [true]]) &&
    twice == (parts.1 ++ parts.1, parts.2 ++ parts.2) &&
    b.claims.map (·.run) == [false, true] &&
    ["count_map", "splitWhile_tr", "mapMaybe", "find", "unzip"].all (fun x => (b.world.bodyAt ["List", x]).isSome) &&
    (b.world.bodyAt ["Either", "partitionEither"]).isSome

private def test (t : Surface.Target) : Check Bool :=
  (Lem.Standard.linkSources t (batch lists either client)).bind fun d => checks d.development

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (test t).toOption == some true &&
  ((Lem.Standard.linkSources t Spine.Tests.sources).bind fun d => Spine.Tests.results d.development).toOption
    == some true

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ((Lem.Standard.linkSources t [("every.lem", Tests.delegated ++ "
    assert pass : scan [true; true]
    assert stop : relay [true; false]")]).map fun d => d.development.claims.map (·.run)).toOption
    == some [true, false]

private def rejects (inputs : Sources) (why : String) : Bool :=
  match Lem.Standard.linkSources .hol inputs with
  | .error e => (Elaboration.parseSources inputs).isOk && e.message.contains why
  | .ok _ => false

-- Different members may put cons before nil in either clause spelling.
-- The first pattern binds `input` at the element type in place of the
-- matched list. Guard and recursive call use different binders.
private def reversedRows := "val first : list bool -> bool
val second : list bool -> bool
let rec first input = match input with
  | input :: xs -> if input then second xs else false
  | [] -> true end
and second (x :: xs) = first xs
and second [] = false
assert a : first [true; false; true; false]
assert b : first [true; true; false; true]
assert c : first []
assert d : second []"

private def checksBoth (text : String) : Bool :=
  [Surface.Target.hol, .isabelle].all fun t =>
    ((Lem.Standard.linkSources t [("mutual.lem", text)]).map fun d =>
      d.development.claims.map (·.run)).toOption == some [true, false, true, false]

#guard checksBoth reversedRows
#guard checksBoth (reversedRows.replace "input :: xs -> if input then second xs"
  "x :: input -> if x then second input")

#guard rejects [("mutual.lem", reversedRows.replace "second xs else" "second [input] else")] "decrease"
#guard rejects [("mutual.lem", reversedRows.replace "second [] =" "second (y :: ys) =")] "base clause"

-- A dictionary, coverage proof or termination request cannot replace a decrease.
#guard rejects (batch (lists.replace "count_map f tl" "count_map f l") either client) "decrease"
#guard rejects (batch lists (either.replace "partitionEither xs" "partitionEither l") client) "decrease"
#guard rejects (batch lists (either.replace "| Right r -> (ll, r::rl)" "") client) "coverage"
#guard rejects (batch lists (either.replace "| [] -> ([], [])" "| [] -> partitionEither l") client) "decrease"
#guard rejects (batch (lists.replace "| Nothing -> mapMaybe f xs" "") either client) "coverage"
#guard rejects (batch (lists.replace "Just y -> y :: (mapMaybe f xs)" "Just y -> mapMaybe f []")
  either client) "decrease"

-- The wildcard overlaps both constructor patterns. Each successful
-- branch sees the original tail despite the repeated parameter name.
private def flags := "type token = Skip | End | Item of bool
val seek : list token -> bool
let rec seek xs = match xs with
  | [] -> false
  | Skip :: xs -> seek xs
  | Item b :: xs -> if b then true else seek xs
  | _ :: xs -> false
end
assert yes : seek [Skip; Item false; Item true]
assert no : seek [Skip; End; Item true]"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ((Lem.Standard.linkSources t [("flags.lem", flags)]).map fun d =>
    d.development.claims.map (·.run)).toOption == some [true, false]

#guard rejects [("flags.lem", flags.replace "| _ :: xs -> false" "")] "coverage"
#guard rejects [("flags.lem", flags.replace "Skip :: xs" "Skip :: ys")] "common tail"
#guard rejects [("flags.lem", flags.replace "Item b :: xs" "Item xs :: xs")] "distinct"
#guard rejects [("flags.lem", flags.replace "else seek xs" "else seek [Skip]")] "decrease"
#guard rejects (batch (lists.replace "unzip xys" "unzip l") either client) "decrease"
#guard rejects (batch (lists.replace "(x, y) :: xys" "(x, x) :: xys") either client) "distinct"
#guard rejects (batch (lists.replace "(x, y) :: xys" "(x, unzip) :: xys") either client)
  "shadows recursive name"

end Silmaril.Logic.Lem.Recursion.Source.StandardTests
