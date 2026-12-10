module

import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare.Defs
meta import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare.Defs

/-! # Original list comparisons through the Standard linker -/

namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare.Tests

-- Pinned bool.lem, basic_classes.lem and list.lem. See NOTICES/Lem/LICENSE.
private def booleans := (sources[0]'(by decide +kernel)).2 ++ "
val (||) [`or`] : bool -> bool -> bool
let (||) b1 b2 = match (b1, b2) with
  | (false, false) -> false
  | _ -> true
end"

private def lists := "open import Basic_classes\n" ++ (sources[1]'(by decide +kernel)).2 ++ "
val lexicographicCompareBy : forall 'a. ('a -> 'a -> ordering) -> list 'a -> list 'a -> ordering

let rec lexicographicCompareBy cmp l1 l2 = match (l1,l2) with
  | ([], []) -> EQ
  | ([], _::_) -> LT
  | (_::_, []) -> GT
  | (x::xs, y::ys) -> begin
      match cmp x y with\x20
        | LT -> LT
        | GT -> GT
        | EQ -> lexicographicCompareBy cmp xs ys
      end
    end
end
declare termination_argument lexicographicCompareBy = automatic
declare {ocaml;hol} rename function lexicographicCompareBy = lexicographic_compare
val lexicographicLessBy : forall 'a. ('a -> 'a -> bool) -> ('a -> 'a -> bool) -> list 'a -> list 'a -> bool
let rec lexicographicLessBy less less_eq l1 l2 = match (l1,l2) with
  | ([], []) -> false
  | ([], _::_) -> true
  | (_::_, []) -> false
  | (x::xs, y::ys) -> ((less x y) || ((less_eq x y) && (lexicographicLessBy less less_eq xs ys)))
end
declare termination_argument lexicographicLessBy = automatic
declare {ocaml;hol} rename function lexicographicLessBy = lexicographic_less
val lexicographicLessEqBy : forall 'a. ('a -> 'a -> bool) -> ('a -> 'a -> bool) -> list 'a -> list 'a -> bool
let rec lexicographicLessEqBy less less_eq l1 l2 = match (l1,l2) with
  | ([], []) -> true
  | ([], _::_) -> true
  | (_::_, []) -> false
  | (x::xs, y::ys) -> (less x y || (less_eq x y && lexicographicLessEqBy less less_eq xs ys))
end
declare termination_argument lexicographicLessEqBy = automatic
declare {ocaml;hol} rename function lexicographicLessEqBy = lexicographic_less_eq"

private def files (ls : String) : Elaboration.Sources :=
  [("bool.lem", booleans), ("basic_classes.lem", "type ordering = LT | EQ | GT"), ("list.lem", ls)]

private def client := "open import Basic_classes List
val equal : bool -> bool -> bool
let equal x y = if x then y else if y then false else true
let always (x : bool) (y : bool) = true
let lt (x : bool) (y : bool) = if x then false else y
let le (x : bool) (y : bool) = if x then y else true
val cmp : bool -> bool -> ordering
let cmp x y = if equal x y then EQ else if x then GT else LT
let a = [false; true]
let b = [false; false]
assert same : listEqualBy equal a a
assert diff : listEqualBy equal a b
assert coarse : listEqualBy always a b
assert size : listEqualBy always a [true]
assert shorter : lexicographicLessBy lt le [false] b
assert longer : lexicographicLessEqBy lt le a [false]
assert strict : lexicographicLessBy lt le a a
assert weak : lexicographicLessEqBy lt le a a
assert less : match lexicographicCompareBy cmp b a with LT -> true | _ -> false end
assert greater : match lexicographicCompareBy cmp a b with GT -> true | _ -> false end
assert tied : match lexicographicCompareBy cmp a a with EQ -> true | _ -> false end"

private def run (t : Surface.Target) (ss : Elaboration.Sources) : Elaboration.Check (List Bool) :=
  (Lem.Standard.linkSources t ss).map fun d => d.development.claims.map (·.run)

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t (files lists ++ [("client.lem", client)])).toOption ==
    some [true, false, true, false, true, false, false, true, true, true, true]

-- The first column uses the third argument. The other two can change.
private def flip := "val flip : list bool -> bool -> list bool -> bool
let rec flip l b r = match (r,l) with
  | ([], []) -> b
  | ([], _::_) -> false
  | (_::_, []) -> true
  | (x::xs, y::ys) -> flip ys (if b then false else true) xs
end
assert odd : flip [true] false [true]
assert two : flip [true; false] false [true; false]
assert left : flip [] false [true]
assert right : flip [true] false []"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t [("flip.lem", flip)]).toOption == some [true, false, true, false]

private def rejects (old new why : String) : Bool :=
  let ss := files (lists.replace old new)
  match run .hol ss with
  | .error e => (Elaboration.parseSources ss).isOk && e.message.contains why
  | .ok _ => false

#guard rejects "listEqualBy eq xs ys" "listEqualBy eq ys xs" "decrease"
#guard rejects "listEqualBy eq xs ys" "(let xs = l1 in listEqualBy eq xs ys)" "decrease"
#guard rejects "([], []) -> true" "([], []) -> listEqualBy eq l1 l2" "decrease"
#guard rejects "lexicographicCompareBy cmp xs ys" "lexicographicCompareBy cmp l1 ys" "decrease"
#guard rejects "([], (_::_))" "([], _)" "nonempty"
#guard rejects "((_::_), [])" "([], (_::_))" "nonempty"
#guard rejects "match (l1,l2)" "match (l1,l1)" "distinct"
#guard rejects "y :: ys" "y :: xs" "distinct"
#guard rejects "  | ((_::_), []) -> false" "" "exhaustive"
#guard rejects "        | GT -> GT" "" "coverage"

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare.Tests
