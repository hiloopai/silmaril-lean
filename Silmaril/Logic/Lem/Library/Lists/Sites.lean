module

public import Silmaril.Logic.Lem.Classes.Dictionary.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Result.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Import

/-! # Selected printer sites of List, List_extra and Sorting at Lem 3802cb0 -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists
open Core Elaboration
open Indreln.Source.Adapter (maybeTy)

/-- The two methods in the pinned Basic_classes.Eq dictionary. Its type
alone imposes no laws on the equality test. -/
def comparison {n} (a : Ty n) : Ty n := .arr a (.arr a .bool)

def eqClass : Classes.Class :=
  ⟨["Basic_classes", "Eq"], [("=", comparison (.param 0)), ("<>", comparison (.param 0))], false⟩

inductive Printer where
  | token (name : String)
  | op (name : String)
  | call (formals : List String) (head : String) (args : List String)
  | zipPair
  | member
  | quantify (universal : Bool)
  deriving DecidableEq, Repr

structure Site where
  scheme : Scheme
  printer : Printer
  deriving DecidableEq

def sourceName (k : Key) : String :=
  if k = Recursion.Spine.Cons.key then "cons"
  else if k = ["List", "++"] then "append" else k.getLastD ""

/-- Look up the **canonical** value, after ASCII alias resolution. Only
actual term representations have entries. In particular, an inline source
replacement has no printer entry for that target. -/
def site? (t : Surface.Target) (k : Key) : Option Site :=
  let a : Ty 1 := .param 0
  let l := a.list
  let p := a.arr .bool
  let x : Ty 2 := .param 0
  let y : Ty 2 := .param 1
  let eq := (eqClass.dict a).arr
  let one := fun b => Scheme.mk 1 b
  let two := fun b => Scheme.mk 2 b
  let select := fun (s : Scheme) (hol isa : Option Printer) =>
    (match t with | .hol => hol | .isabelle => isa | _ => none).map (Site.mk s)
  let both := fun s h i => select s (some (.token h)) (some (.token i))
  let hol := fun s h => select s (some (.token h)) none
  let isa := fun s i => select s none (some (.token i))
  match k with
  | ["List", "::"] => select Recursion.Spine.Cons.scheme (some (.op "::")) (some (.op "#"))
  | ["List", "null"] => hol (one (l.arr .bool)) "NULL"
  | ["List", "length"] => both (one (l.arr .nat)) "LENGTH" "List.length"
  | ["List", "listEqual"] => select (one (eq (comparison l))) (some (.op "=")) (some (.op "="))
  | ["List", "++"] => select (one (l.arr (l.arr l))) (some (.op "++")) (some (.op "@"))
  | ["List", "snoc"] => hol (one (a.arr (l.arr l))) "SNOC"
  | ["List", "reverseAppend"] => hol (one (l.arr (l.arr l))) "REV"
  | ["List", "reverse"] => both (one (l.arr l)) "REVERSE" "List.rev"
  | ["List", "map"] => both (two ((x.arr y).arr (x.list.arr y.list))) "MAP" "List.map"
  | ["List", "foldl"] => both (two ((x.arr (y.arr x)).arr (x.arr (y.list.arr x)))) "FOLDL" "List.foldl"
  | ["List", "foldr"] => select (two (Core.Lists.foldTy x y)) (some (.token "FOLDR"))
      (some (.call ["f", "b", "l"] "List.foldr" ["f", "l", "b"]))
  | ["List", "concat"] => both (one (l.list.arr l)) "FLAT" "List.concat"
  | ["List", "all"] => select (one (p.arr (l.arr .bool))) (some (.token "EVERY")) (some (.quantify true))
  | ["List", "any"] => select (one (p.arr (l.arr .bool))) (some (.token "EXISTS")) (some (.quantify false))
  | ["List", "index"] => isa (one (l.arr (.arr .nat (maybeTy a)))) "index"
  | ["List", "findIndices"] => isa (one (p.arr (l.arr (.list .nat)))) "find_indices"
  | ["List", "findIndex"] => isa (one (p.arr (l.arr (maybeTy .nat)))) "find_index"
  | ["List", "genlist"] => both (one (.arr (.arr .nat a) (.arr .nat l))) "GENLIST" "genlist"
  | ["List", "replicate"] => both (one (.arr .nat (a.arr l))) "REPLICATE" "List.replicate"
  | ["List", "splitAt"] => isa (one (.arr .nat (l.arr (l.prod l)))) "split_at"
  | ["List", "take"] => both (one (.arr .nat (l.arr l))) "TAKE" "List.take"
  | ["List", "drop"] => both (one (.arr .nat (l.arr l))) "DROP" "List.drop"
  | ["List", "isPrefixOf"] => hol (one (eq (comparison l))) "isPREFIX"
  | ["List", "update"] => select (one (l.arr (.arr .nat (a.arr l))))
      (some (.call ["l", "n", "e"] "LUPDATE" ["e", "n", "l"])) (some (.token "List.list_update"))
  | ["List", "elem"] => select (one (eq (a.arr (l.arr .bool)))) (some (.token "MEM")) (some .member)
  | ["List", "find"] => isa (one (p.arr (l.arr (maybeTy a)))) "List.find"
  | ["List", "lookup"] => select (two ((eqClass.dict x).arr (x.arr ((x.prod y).list.arr (maybeTy y)))))
      none (some (.call ["x", "l"] "Map.map_of" ["l", "x"]))
  | ["List", "filter"] => both (one (p.arr (l.arr l))) "FILTER" "List.filter"
  | ["List", "partition"] => isa (one (p.arr (l.arr (l.prod l)))) "List.partition"
  | ["List", "reversePartition"] => hol (one (p.arr (l.arr (l.prod l)))) "PARTITION"
  | ["List", "deleteFirst"] => isa (one (p.arr (l.arr (maybeTy l)))) "delete_first"
  | ["List", "delete"] => isa (one (eq (a.arr (l.arr l)))) "remove1"
  | ["List", "zip"] => isa (two (x.list.arr (y.list.arr (x.prod y).list))) "List.zip"
  | ["List", "unzip"] => both (two ((x.prod y).list.arr (x.list.prod y.list))) "UNZIP" "list_unzip"
  | ["List", "allDistinct"] => hol (one (eq (l.arr .bool))) "ALL_DISTINCT"
  | ["List_extra", "head"] => both (one (l.arr a)) "HD" "List.hd"
  | ["List_extra", "tail"] => both (one (l.arr l)) "TL" "List.tl"
  | ["List_extra", "last"] => both (one (l.arr a)) "LAST" "List.last"
  | ["List_extra", "init"] => both (one (l.arr l)) "FRONT" "List.butlast"
  | ["List_extra", "nth"] => select (one (l.arr (.arr .nat a)))
      (some (.call ["l", "n"] "EL" ["n", "l"])) (some (.token "List.nth"))
  | ["List_extra", "zipSameLength"] => select (two (x.list.arr (y.list.arr (x.prod y).list)))
      (some .zipPair) none
  | ["Sorting", "isPermutation"] => select (one (eq (comparison l)))
      (some (.token "PERM")) (some (.op "<~~>"))
  | ["Sorting", "isSortedBy"] => both (one ((comparison a).arr (l.arr .bool))) "SORTED" "sorted_wrt"
  | ["Sorting", "insertBy"] => isa (one ((comparison a).arr (a.arr (l.arr l)))) "insert_sort_insert_by"
  | ["Sorting", "insertSortBy"] => isa (one ((comparison a).arr (l.arr l))) "insert_sort_by"
  | ["Sorting", "sortBy"] => both (one ((comparison a).arr (l.arr l))) "QSORT" "sort_by"
  | _ => none

end Silmaril.Logic.Lem.Library.Lists
