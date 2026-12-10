module

import Silmaril.Logic.Lem.Recursion.Source.StandardTests
meta import Silmaril.Logic.Lem.Recursion.Source.StandardTests

/-! # Paired recursion and a recursion-free wrapper in the standard linker -/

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
val zipSameLength : forall 'a 'b. list 'a -> list 'b -> list ('a * 'b)
let rec zipSameLength l1 l2 = match (l1, l2) with
  | (x :: xs, y :: ys) -> (x, y) :: zipSameLength xs ys
  | ([], []) -> []
  | _ -> failwith \"List_extra.zipSameLength of different length lists\"
end
declare termination_argument zipSameLength = automatic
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
let d = splitAtAcc [false; true] 1 xs"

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
    return pairs == [(true, [false]), (false, [true])] && exact == pairs && mismatch == pairs &&
      a == ([], [true, false, true]) && b == ([true, false], [true]) && c == ([true, false, true], []) &&
      d == ([true, false, true], [false, true])

#guard [Surface.Target.hol, .isabelle].all fun t => (run t).toOption == some true

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Tests
