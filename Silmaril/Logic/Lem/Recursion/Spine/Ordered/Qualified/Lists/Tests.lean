module

import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Input
meta import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Input

/-! # Qualified source recursion with two distinguishable dictionaries -/

namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Tests

private def client := "open import Bool Basic_classes List
instance (Eq bool)
  let (=) x y = true
  let (<>) x y = false
end
assert longer : isPrefixOf [] [false]
assert short : isPrefixOf [true] []
assert diff : isPrefixOf [false; false] [true; true]
assert same : isPrefixOf [true] [true]
assert dist : allDistinct [true; false]
assert dup : allDistinct [true; true]"

private def ss := sources false ++ [("client.lem", client)]

private def edit (files : Elaboration.Sources) (old new : String) :=
  files.map fun (f, s) => (f, s.replace old new)

private def observed (files : Elaboration.Sources) (expected : List Bool) : Bool :=
  [false, true].all fun isa =>
    ((Lem.Standard.linkSources (target isa) files).map fun d =>
      d.development.claims.map (·.run)).toOption == some expected

private def always := [true, false, true, true, false, false]
private def never := [true, false, false, false, true, true]

#guard observed ss always
#guard observed (edit ss "let (=) x y = true" "let (=) x y = false") never

-- The same local dictionary reaches a call beneath a binder, and a
-- local with the self name hides that function in the ordinary way.
#guard observed (edit ss "isPrefixOf xs ys" "(fun z -> isPrefixOf xs z) ys") always
#guard observed (edit ss "isPrefixOf xs ys" "(let isPrefixOf = false in isPrefixOf)")
  [true, false, false, false, false, false]
#guard observed (edit ss "x::l') -> not (elem x l') && allDistinct l'" "x::l) -> not (elem x l) && allDistinct l") always
#guard observed (edit ss "x::l') -> not (elem x l')" "l::l') -> not (elem l l')") always

-- The second type parameter carries a different class. The cons-first
-- match shadows the middle parameter and can exchange the other two.
private def choose := "class (Mark 'b)
  val marked : 'b -> bool
end
instance (Mark bool)
  let marked x = x
end
val choose : forall 'a 'b. Mark 'b => 'a -> list 'b -> 'a -> 'a
let rec choose a xs b = match xs with
  | x :: xs -> if marked x then choose b xs a else choose a xs b
  | [] -> a
end
assert even : choose false [true; true] true
assert odd : choose false [true; false] true"

#guard observed [("choose.lem", choose)] [false, true]

private def rejects (files : Elaboration.Sources) (why : String) : Bool :=
  (Elaboration.parseSources files).isOk && [false, true].all fun isa =>
    match Lem.Standard.linkSources (target isa) files with
    | .error e => e.message.contains why
    | .ok _ => false

#guard rejects (edit ss "([], _) -> true" "([], _) -> isPrefixOf l1 l2") "decrease"
#guard rejects (edit ss "isPrefixOf xs ys" "isPrefixOf l1 ys") "decrease"
#guard rejects (edit ss "isPrefixOf xs ys" "(let xs = l1 in isPrefixOf xs ys)") "decrease"
#guard rejects (edit ss "isPrefixOf xs ys" "(let f = isPrefixOf in f xs ys)") "decrease"
#guard rejects (edit ss "allDistinct l'" "allDistinct l") "decrease"
#guard rejects (edit ss "([], _) -> true" "([], []) -> true") "exhaustive"
#guard rejects (edit ss "(_::_, []) -> false" "(_, []) -> false") "nonempty"

-- Two nominal classes with the same dictionary carrier are not interchangeable.
private def other := edit ss "val isPrefixOf" "class ( Eq2 'a )
val yes : 'a -> 'a -> bool
val no : 'a -> 'a -> bool
end
val isPrefixOf"

private def sig := "Eq 'a => list 'a -> list 'a -> bool"

#guard rejects (edit other sig "Eq2 'a => list 'a -> list 'a -> bool") "dictionary"
#guard rejects (edit other sig "Eq 'a, Eq2 'a => list 'a -> list 'a -> bool") "one frozen"
#guard rejects (edit ss sig "Eq 'a => list 'a -> list bool -> bool") "overloaded"
#guard rejects (sources true) "predicate"

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Tests
