module

public import Silmaril.Logic.Lem.Recursion.Source.Hooks
public import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Recursion.Source.Hooks
meta import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Imports and instances of structural functions in Lem's list library -/

namespace Silmaril.Logic.Lem.Recursion.Spine.Tests

open Elaboration (Check Sources)

/-- Excerpts from library/list.lem at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
See NOTICES/Lem/LICENSE. Whitespace and comments are normalized. -/
@[expose] public def library := "val (::) : forall 'a. 'a -> list 'a -> list 'a

val (++) : forall 'a. list 'a -> list 'a -> list 'a
let rec (++) xs ys = match xs with
  | [] -> ys
  | x :: xs' -> x :: (xs' ++ ys)
end

val reverseAppend : forall 'a. list 'a -> list 'a -> list 'a
let rec reverseAppend l1 l2 = match l1 with
  | [] -> l2
  | x :: xs -> reverseAppend xs (x :: l2)
end
declare termination_argument reverseAppend = automatic

val reverse : forall 'a. list 'a -> list 'a
let reverse l = reverseAppend l []

val map_tr : forall 'a 'b. list 'b -> ('a -> 'b) -> list 'a -> list 'b
let rec map_tr rev_acc f l = match l with
  | [] -> reverse rev_acc
  | x :: xs -> map_tr ((f x) :: rev_acc) f xs
end

val foldl : forall 'a 'b. ('a -> 'b -> 'a) -> 'a -> list 'b -> 'a
let rec foldl f b l = match l with
  | [] -> b
  | x :: xs -> foldl f (f b x) xs
end
declare termination_argument foldl = automatic

val foldr : forall 'a 'b. ('a -> 'b -> 'b) -> 'b -> list 'a -> 'b
let rec foldr f b l = match l with
  | [] -> b
  | x :: xs -> f x (foldr f b xs)
end
declare termination_argument foldr = automatic

val filter : forall 'a. ('a -> bool) -> list 'a -> list 'a
let rec filter P l = match l with
  | [] -> []
  | x :: xs -> if (P x) then x :: (filter P xs) else filter P xs
end
declare termination_argument filter = automatic"

@[expose] public def client := "open import List
let id x = x
let first (x : bool) (y : bool) = x
let last (x : bool) (y : bool) = y
let wrap (x : bool) = [x]
let xs = [false; true]
let ys = [true; false]
let joined = xs ++ ys
let back = reverseAppend xs ys
let kept = filter id joined
let wrapped = map_tr [[true]] wrap xs
assert left : foldl last false xs
assert right : foldr first true xs
assert present : foldr first false kept"

@[expose] public def sources : Sources := [("client.lem", client), ("list.lem", library)]

private def run (t : Surface.Target) (ss : Sources) :=
  Elaboration.linkSourcesWith (Source.policy t) Core.TypeModel.unit (Source.hooks t _) ss

public def readValue {t reg w fs} (b : Elaboration.Build t reg w fs) (x : String) (a : Core.Ty 0) :
    Check (@Core.Val _ b.world.types Fin.elim0 a) := do
  let v ← b.exported ⟨⟨default, "Client"⟩, [⟨default, x⟩]⟩ a
  return @Core.Term.value _ b.world.types _ _ b.world.runtime v.term Fin.elim0

/-- Reusable with any composition containing the recursion adapter. -/
public def results {t reg w fs} (b : Elaboration.Build t reg w fs) : Check Bool := do
  let (js : List Bool) ← readValue b "joined" (.list .bool)
  let (bs : List Bool) ← readValue b "back" (.list .bool)
  let (ks : List Bool) ← readValue b "kept" (.list .bool)
  let (ws : List (List Bool)) ← readValue b "wrapped" (.list (.list .bool))
  return b.claims.map (·.run) == [true, false, true] &&
    js == [false, true, true, false] && bs == [true, false, true, false] &&
    ks == [true, true] && ws == [[true], [false], [true]] &&
    ["++", "reverseAppend", "map_tr", "foldl", "foldr", "filter"].all
      (fun x => (b.world.bodyAt ["List", x]).isSome)

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ((run t sources).bind fun d => results d.development).toOption == some true

private def rejects (src msg : String) : Bool :=
  match run .hol [("list.lem", src)] with
  | .ok _ => false
  | .error e => e.message.contains msg && (Surface.parseFileNamed "list.lem" src).isOk

private def spec := "val f : forall 'a. bool -> list 'a -> bool
let rec f p xs = match xs with [] -> p | x :: ys -> "

#guard rejects (spec ++ "f p xs end declare termination_argument f = automatic") "decrease"
#guard rejects (spec ++ "if p then f p ys else f p [x] end") "decrease"
#guard rejects (spec ++ "let ys = xs in f p ys end") "decrease"
#guard rejects (spec ++ "let g = f p in g ys end") "decrease"
-- The recursive name is monomorphic at the current type parameters.
#guard rejects (spec ++ "f p [true] end") "type mismatch"
#guard rejects "val (::) : bool -> list bool -> list bool" "specification"
#guard rejects (spec ++ "f p (x :: ys) end") "unbound"
#guard rejects "val f : bool -> list bool -> bool
  let rec f p xs = match xs with [] -> p | x :: p -> f x p end" "distinct"
#guard rejects "val f : bool -> list bool -> bool
  let rec f p xs = match xs with [] -> p end" "exhaustive"

-- The tail may shadow the list parameter. Another local of the
-- same name, even under a lambda, is not certified as a subterm.
private def shadow := spec.replace "x :: ys" "x :: xs"
#guard (run .isabelle [("list.lem", shadow ++ "f p xs end")]).isOk
#guard rejects (shadow ++ "let xs = [x] in f p xs end") "decrease"
#guard rejects (shadow ++ "let bad (xs : list 'a) = f p xs in bad [x] end") "decrease"
#guard rejects (spec.replace "x :: ys" "x :: f" ++ "p end") "shadows recursive name"

end Silmaril.Logic.Lem.Recursion.Spine.Tests
