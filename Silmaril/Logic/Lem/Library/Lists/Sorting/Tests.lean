module

public import Silmaril.Logic.Lem.Library.Lists.Tests
import Silmaril.Logic.Lem.Library.Lists.Sorting.Thms
import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Library.Lists.Extra.Tests
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Library.Lists.Extra.Tests
meta import Silmaril.Logic.Lem.Library.Lists.Tests

/-! # Ordinary list recursion and both Sorting target profiles -/

namespace Silmaril.Logic.Lem.Library.Lists.Sorting.Tests
open Elaboration

/-- Selected declarations of library/sorting.lem at
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE. -/
@[expose] public def sorting := "open import List
val insertBy : forall 'a. ('a -> 'a -> bool) -> 'a -> list 'a -> list 'a
val insertSortBy: forall 'a. ('a -> 'a -> bool) -> list 'a -> list 'a
let rec insertBy cmp e l = match l with
  | [] -> [e]
  | x :: xs -> if cmp x e then x :: (insertBy cmp e xs) else (e :: x :: xs)
end
declare termination_argument insertBy = automatic
let insertSortBy cmp l = List.foldl (fun l e -> insertBy cmp e l) [] l
declare isabelle target_rep function insertBy = `insert_sort_insert_by`
declare isabelle target_rep function insertSortBy = `insert_sort_by`
val sortBy: forall 'a. ('a -> 'a -> bool) -> list 'a -> list 'a
let inline sortBy = insertSortBy
declare hol      target_rep function sortBy = `QSORT`
declare isabelle target_rep function sortBy = `sort_by`"

@[expose] public def sources : Sources :=
  [("list.lem", Recursion.Spine.Tests.library ++ Lists.Tests.directives),
   ("sorting.lem", sorting),
   ("client.lem", "open import Sorting List
let tied (x : bool) (y : bool) = true
let le (x : bool) (y : bool) = if x then y else true
let first (x : bool) (y : bool) = x
assert tie : foldr first false (sortBy tied [true; false])
assert ordered : foldr first true (insertSortBy le [true; false])")]

private def run (t : Surface.Target) (ss : Sources) : Check (Nat × List Bool) :=
  (Standard.linkSources t ss).map fun b =>
    (b.foreignSites.length, b.development.claims.map Claim.run)

#guard (run .hol sources).toOption == some (8, [true, false])
#guard (run .isabelle sources).toOption == some (9, [true, false])
#guard (run .hol Lists.Tests.sources).toOption == some (7, [true, false, true])
#guard (run .isabelle Lists.Tests.sources).toOption == some (6, [true, false, true])
#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t Extra.Tests.sources).toOption == some (2, [false, true, false, false])

end Silmaril.Logic.Lem.Library.Lists.Sorting.Tests
