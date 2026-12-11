module

import Silmaril.Logic.Lem.Recursion.Spine.DestInit.Defs
import Silmaril.Logic.Lem.Recursion.Source.StandardTests
meta import Silmaril.Logic.Lem.Recursion.Spine.DestInit.Defs
meta import Silmaril.Logic.Lem.Recursion.Source.StandardTests

/-! # Unsigned helpers, row order, and the scope of a shadowed parameter -/

namespace Silmaril.Logic.Lem.Recursion.Spine.DestInit.Tests

-- Excerpts from library/list.lem at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
-- See NOTICES/Lem/LICENSE.
private def helpers := "val findIndices : forall 'a. ('a -> bool) -> list 'a -> list nat

let rec findIndices_aux (i:nat) P l =
  match l with
    | []      -> []
    | x :: xs -> if P x then i :: findIndices_aux (i + 1) P xs else findIndices_aux (i + 1) P xs
 end
let findIndices P l = findIndices_aux 0 P l
declare termination_argument findIndices_aux = automatic
val mapi : forall 'a 'b. (nat -> 'a -> 'b) -> list 'a -> list 'b
let rec mapiAux f (n : nat) l = match l with
  | [] -> []
  | x :: xs -> (f n x) :: mapiAux f (n + 1) xs
end
let mapi f l = mapiAux f 0 l
val     catMaybes : forall 'a. list (maybe 'a) -> list 'a
let rec catMaybes xs =
  match xs with
    | [] ->
        []
    | (Nothing :: xs') ->
        catMaybes xs'
    | (Just x :: xs') ->
        x :: catMaybes xs'
  end"

private def batch (extra : String) : Elaboration.Sources :=
  ("num.lem", Source.StandardTests.numbers) :: sources.map fun (nm, src) =>
    (nm, if nm == "list.lem" then "open import Num\n" ++ src ++ "\n" ++ extra else src)

private def client := "open import Num List Maybe
let input = [true; false; true]
let id (b : bool) = b
let atIndex (i : nat) (b : bool) = if b then i else (99 : nat)
let positions = findIndices id input
let five = (5:nat)
let shifted = findIndices_aux five id input
let indexed = mapi atIndex input
let four = (4:nat)
let indexedFrom = mapiAux atIndex four input
val items : list (maybe bool)
let items = [Just true; Nothing; Just false]
let present = catMaybes items
let acc = dest_init_aux [false; true] false input
val inspectLast : list bool -> bool
let inspectLast xs = match dest_init xs with
  | Just (ys, x) -> x
  | Nothing -> false
end
assert yes : inspectLast input
assert empty : inspectLast []"

private def results {t r w fs} (b : Elaboration.Build t r w fs) : Elaboration.Check Bool := do
  let read := Spine.Tests.readValue b
  let (positions : List Nat) ← read "positions" (.list .nat)
  let (shifted : List Nat) ← read "shifted" (.list .nat)
  let (indexed : List Nat) ← read "indexed" (.list .nat)
  let (indexedFrom : List Nat) ← read "indexedFrom" (.list .nat)
  let (present : List Bool) ← read "present" (.list .bool)
  let (acc : List Bool × Bool) ← read "acc" (.prod (.list .bool) .bool)
  return positions == [0, 2] && shifted == [5, 7] && indexed == [0, 99, 2] && indexedFrom == [4, 99, 6] &&
    present == [true, false] && acc == ([true, false, false, true, false], true) && b.claims.map (·.run) == [true, false] &&
    ["dest_init_aux", "findIndices_aux", "mapiAux", "catMaybes"].all (fun x => (b.world.bodyAt ["List", x]).isSome)

private def run (isa : Bool) : Elaboration.Check Bool :=
  (Lem.Standard.linkSources (target isa) (batch helpers ++ [("client.lem", client)])).bind fun d =>
    results d.development

#guard [false, true].all fun isa => (run isa).toOption == some true

private def ordered := "let rec h xs = match xs with
  | (xs :: rest) -> if xs then h rest else false
  | [] -> true end
let rec t ys = match ys with
  | b :: ys -> if b then t ys else false
  | [] -> true end
val left : forall 'a. 'a -> list 'a -> 'a
let rec left def xs = match xs with
  | xs :: tail -> left xs tail
  | [] -> def end
val first : list bool -> bool
let rec first l = match l with
  | true :: xs -> first xs
  | [] -> true
  | _ :: xs -> false end
assert a : h [true;false]
assert b : t [true]
assert c : left true [true;false]
assert d : first [true]
assert e : first [true;false]"

#guard [false, true].all fun isa =>
  ((Lem.Standard.linkSources (target isa) [("order.lem", ordered)]).toOption.map
    (fun d => d.development.claims.map (·.run))) == some [false, true, false, true, false]

private def rejects (src : String) (reason : String) : Bool :=
  let files := batch src
  (Elaboration.parseSources files).isOk && [false, true].all fun isa =>
    match Lem.Standard.linkSources (target isa) files with
    | .ok _ => false
    | .error e => e.message.contains reason

#guard rejects (helpers.replace "(i + 1)" "(i + true)") "infer"
#guard rejects (helpers.replace "(i + 1)" "(i - 1)") "unbound value"
#guard rejects (helpers.replace "P xs" "P l") "decrease"
#guard rejects ("val findIndices_aux : nat -> bool -> list bool -> list nat\n" ++ helpers) "function"
#guard rejects (ordered.replace "h rest" "h (xs :: rest)") "decrease"
#guard rejects (ordered.replace "t ys else" "t (b :: ys) else") "decrease"
#guard rejects (ordered.replace "| _ :: xs -> false" "| [] -> false") "cons"
#guard rejects (ordered.replace "| _ :: xs -> false" "| true :: xs -> false") "coverage"
#guard rejects "val bad : bool -> list bool -> bool
  let rec bad b xs = match xs with | [] -> b | bad :: t -> bad end" "shadows recursive name"
#guard rejects "val bad : list bool -> list bool -> bool
  let rec bad xs xs = match xs with | [] -> true | x :: t -> x end" "distinct"
#guard rejects "let rec bad xs = match xs with [] -> true | x :: t -> bad x end" "infer"
#guard rejects "let rec triple xs = match xs with [] -> (true,true,true) | x :: t -> triple t end" "grouping"

end Silmaril.Logic.Lem.Recursion.Spine.DestInit.Tests
