module

import Silmaril.Logic.Lem.Recursion.Source.StandardTests
meta import Silmaril.Logic.Lem.Recursion.Source.StandardTests

/-! # Ordered list matches and a recursion-free wrapper in the standard linker -/

namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Tests

open Elaboration (Sources Check)

-- Selected declarations from library/{list,list_extra}.lem at
-- 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE.
private def zipSrc := "val zip : forall 'a 'b. list 'a -> list 'b -> list ('a * 'b)
let rec zip l1 l2 = match (l1, l2) with
  | (x :: xs, y :: ys) -> (x, y) :: zip xs ys
  | _ -> []
end
declare termination_argument zip = automatic
declare isabelle target_rep function zip = `List.zip`
declare {ocaml;hol} rename function zip = list_combine"

private def extra := "open import List Assert_extra
val last : forall 'a. list 'a -> 'a
let rec last l = match l with | [x] -> x | x1::x2::xs -> last (x2 :: xs) | [] -> failwith \"List_extra.last of empty list\" end
declare compile_message last = \"last is only defined on non-empty list and should therefore be avoided. Use matching instead and handle the empty case explicitly.\"
declare hol      target_rep function last = `LAST`
declare isabelle target_rep function last = `List.last`
val init : forall 'a. list 'a -> list 'a
let rec init l = match l with | [x] -> [] | x1::x2::xs -> x1::(init (x2::xs)) | [] -> failwith \"List_extra.init of empty list\" end
declare compile_message init = \"init is only defined on non-empty list and should therefore be avoided. Use matching instead and handle the empty case explicitly.\"
declare hol      target_rep function init = `FRONT`
declare isabelle target_rep function init = `List.butlast`
val zipSameLength : forall 'a 'b. list 'a -> list 'b -> list ('a * 'b)
let rec zipSameLength l1 l2 = match (l1, l2) with
  | (x :: xs, y :: ys) -> (x, y) :: zipSameLength xs ys
  | ([], []) -> []
  | _ -> failwith \"List_extra.zipSameLength of different length lists\"
end
declare termination_argument zipSameLength = automatic
declare compile_message zipSameLength = \"zipSameLength is undefined if the two lists have different lengths\"
declare hol target_rep function zipSameLength l1 l2 = `ZIP` (l1, l2)"

private def splitSrc := "val splitAtAcc : forall 'a. list 'a -> nat -> list 'a -> (list 'a * list 'a)
let rec splitAtAcc revAcc n l =
  match l with
    | []    -> (reverse revAcc, [])
    | x::xs -> if n <= 0 then (reverse revAcc, l) else splitAtAcc (x::revAcc) (n-1) xs
  end

val splitAt : forall 'a. nat -> list 'a -> (list 'a * list 'a)
let rec splitAt n l =
   splitAtAcc [] n l
declare termination_argument splitAt = automatic
declare isabelle target_rep function splitAt = `split_at`
declare {ocaml;hol} rename function splitAt = split_at"

private def numbers := "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
val natLessEqual : nat -> nat -> bool
class (Ord 'a) val (<=) : 'a -> 'a -> bool end
instance (Ord nat) let (<=) = natLessEqual end
val natMinus : nat -> nat -> nat
class (NumMinus 'a) val (-) : 'a -> 'a -> 'a end
instance (NumMinus nat) let (-) = natMinus end"

private def client := "open import List List_extra Num
let xs = [true; false; true]
let ys = [[false]; [true]]
let pairs = zip xs ys
let exact = zipSameLength [true; false] ys
let mismatch = zipSameLength xs ys
let a = splitAt 0 xs
let b = splitAt 2 xs
let c = splitAt 9 xs
let d = splitAtAcc [false; true] 1 xs
let rest = init xs
let e = init ([] : list bool)
let one = init [true]
assert empty : last ([] : list bool)
assert singleton : last [true]
assert several : last xs
assert shorter : last (init xs)"

private def sources (ls ext : String) : Sources :=
  [("client.lem", client), ("list_extra.lem", ext), ("list.lem", "open import Num\n" ++ ls),
   ("num.lem", numbers), ("assert_extra.lem", "val failwith : forall 'a. string -> 'a")]

private def library := Spine.Tests.library ++ "\n" ++ zipSrc ++ "\n" ++ splitSrc

private def run (t : Surface.Target) : Check Bool :=
  (Lem.Standard.linkSources t (sources library extra)).bind fun src => do
    let read := Spine.Tests.readValue src.development
    let l := Core.Ty.list (Core.Ty.bool (n := 0))
    let ps := Core.Ty.list (.prod .bool l)
    let (pairs : List (Bool × List Bool)) ← read "pairs" ps
    let (exact : List (Bool × List Bool)) ← read "exact" ps
    let (mismatch : List (Bool × List Bool)) ← read "mismatch" ps
    let (a : List Bool × List Bool) ← read "a" (.prod l l)
    let (b : List Bool × List Bool) ← read "b" (.prod l l)
    let (c : List Bool × List Bool) ← read "c" (.prod l l)
    let (d : List Bool × List Bool) ← read "d" (.prod l l)
    let (rest : List Bool) ← read "rest" l
    let (e : List Bool) ← read "e" l
    let (one : List Bool) ← read "one" l
    return rest == [true, false] && e == [] && one == [] &&
      src.development.claims.map (·.run) == [false, true, true, false] && pairs == [(true, [false]), (false, [true])] && exact == pairs && mismatch == pairs &&
      a == ([], [true, false, true]) && b == ([true, false], [true]) && c == ([true, false, true], []) &&
      d == ([true, false, true], [false, true])

#guard [Surface.Target.hol, .isabelle].all fun t => (run t).toOption == some true

-- An observable mismatch after a prefix. The global xs in
-- the fallback must stay free of the first pattern's tail binder.
private def mark := "val (::) : forall 'a. 'a -> list 'a -> list 'a
let xs = [true]
val mark : list bool -> list bool -> list bool
let rec mark l r = match (l, r) with
  | (x :: xs, y :: ys) -> x :: mark xs ys
  | ([], []) -> []
  | _ -> xs
end"

private def outerScope (t : Surface.Target) : Check Bool :=
  (Lem.Standard.linkSources t [("list.lem", mark), ("client.lem", "open import List
    let a = mark [false; false] [true]
    let b = mark [false] [true; true]
    let c = mark [false] [true]")]).bind fun d => do
    let read := Spine.Tests.readValue d.development
    let (a : List Bool) ← read "a" (.list .bool)
    let (b : List Bool) ← read "b" (.list .bool)
    let (c : List Bool) ← read "c" (.list .bool)
    return a == [false, true] && b == a && c == [false]

#guard [Surface.Target.hol, .isabelle].all fun t => (outerScope t).toOption == some true

private def rejects (ls why : String) : Bool :=
  let ss := [("list.lem", ls)]
  match Lem.Standard.linkSources .hol ss with
  | .error e => (Elaboration.parseSources ss).isOk && e.message.contains why
  | .ok _ => false

#guard rejects (mark.replace "mark xs ys" "mark l ys") "decrease"
#guard rejects (mark.replace "mark xs ys" "(let xs = l in mark xs ys)") "decrease"
#guard rejects (mark.replace "| _ -> xs" "| _ -> mark l r") "decrease"
#guard rejects (mark.replace "(l, r)" "(r, l)") "in order"
#guard rejects (mark.replace "y :: ys" "y :: xs") "distinct"
#guard rejects (mark.replace "| _ -> xs" "") "wildcard"
#guard rejects (mark.replace "([], [])" "_") "wildcard"
#guard rejects "val loop : forall 'a. list 'a -> list 'a
let rec loop xs = loop xs
declare termination_argument loop = automatic" "decrease"

private def endRow := "val endValue : list bool -> bool
let rec endValue l = match l with
  | [x] -> x
  | x1::x2::xs -> if x1 then endValue (x2 :: xs) else false
  | [] -> true
end"
private def consSpec := "val (::) : forall 'a. 'a -> list 'a -> list 'a\n"
private def endSrc := consSpec ++ endRow

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ((Lem.Standard.linkSources t [("list.lem", endSrc ++ "
    assert base : endValue []
    assert yes : endValue [true; true]
    assert no : endValue [true; false; true]")]).map fun d => d.development.claims.map (·.run)).toOption
      == some [true, true, false]

#guard rejects (endSrc.replace "x2 :: xs" "x1 :: xs") "decrease"
#guard rejects (endSrc.replace "x2 :: xs" "x2 :: l") "decrease"
#guard rejects (endSrc.replace "endValue (x2 :: xs)" "(let xs = l in endValue (x2 :: xs))") "decrease"
#guard rejects (endSrc.replace "[x] -> x" "[x] -> endValue l") "decrease"
#guard rejects (endSrc.replace "x1::x2::xs" "x1::x1::xs") "distinct"

-- The canonical constructor exists, but the local import masks it.
private def shadowed : Sources :=
  [("list.lem", consSpec), ("other.lem", consSpec ++ "let (::) x xs = xs"),
   ("client.lem", "open import List\nopen import Other\n" ++ endRow)]

#guard match Lem.Standard.linkSources .hol shadowed with
  | .error e => e.message.contains "decrease"
  | .ok _ => false

-- Even an exact canonical key and scheme do not certify a bad saved body.
private def wrong : Elaboration.World :=
  (Elaboration.World.start {target := .hol} Core.TypeModel.unit).extend
    Cons.key Cons.scheme (.lam (.lam (.var 0)))

#guard (scopedCons? wrong).isNone

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Tests
