module

import Silmaril.Logic.Lem.Pattern.Linker.Standard.Thms
import Silmaril.Logic.Lem.Pattern.Partial.Standard
meta import Silmaril.Logic.Lem.Pattern.Partial.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Generalizing original match arms in the standard file linker -/

namespace Silmaril.Logic.Lem.Pattern.Linker.Constraints.Tests

open Elaboration

-- Replay the exact parse, generalized scheme and both outcomes in the kernel.
open scoped Shallow
private def source := lem_files% ["p.lem" =>
  "let pick cmp x = match x with (true,a,b) -> cmp a b | _ -> false end"]
private def linked := lem_standard% source .hol
private def ref := lem_export% linked.development ["P", "pick"]
  ⟨2, .arr (.arr (.param 0) (.arr (.param 1) .bool)) (.arr (.prod .bool (.prod (.param 0) (.param 1))) .bool)⟩
private def pick (A B : HOL.Pointed) :
    (A.carrier → B.carrier → Bool) → (Bool × A.carrier × B.carrier) → Bool := lem_at% ref [A, B]

example (A B : HOL.Pointed) (f : A.carrier → B.carrier → Bool) (x : A.carrier) (y : B.carrier) :
    pick A B f (true, x, y) = f x y := by lem_rfl
example (A B : HOL.Pointed) (f : A.carrier → B.carrier → Bool) (x : A.carrier) (y : B.carrier) :
    pick A B f (false, x, y) = false := by lem_rfl

private def run (target : Surface.Target) (src : String) : Check (List Bool) :=
  (Standard.linkSources target [("test.lem", src)]).map fun d => d.development.claims.map Claim.run

private def both (src : String) (bs : List Bool) :=
  [Surface.Target.hol, .isabelle].all fun t => (run t src).toOption == some bs

private def rejects (src : String) :=
  [Surface.Target.hol, .isabelle].all fun t => !(run t src).isOk

-- The first arm alone supplies no payload types. Use the same definition
-- at two instances, including one with different left and right carriers.
private def imports := [("base.lem", "type box 'a = Empty | Full of 'a")]
private def body := "open import Base module B = Base
  let testBox cmp x y = match (x,y) with
    (B.Empty, Empty) -> true | (Full x, B.Full y) -> cmp x y | _ -> false
  end
  val exported : forall 'a 'b. ('a -> 'b -> bool) -> box 'a -> box 'b -> bool
  let exported = testBox
  val last : bool -> (bool * bool) -> bool
  let last x (_,y) = if x then false else y
  assert a : testBox last (Full false) (Full (false,true))
  assert b : testBox last Empty Empty
  assert c : testBox last Empty (Full (true,true))
  assert d : testBox (fun x y -> if y then x else false) (Full true) (Full true)"

private def continued (t : Surface.Target) : Check Bool :=
  (Standard.linkSources t imports).bind fun base =>
  (Standard.linkAfter base [("use.lem", body)]).map fun d => Id.run do
    let w := d.development.world
    let some c := w.lookup ["Use","testBox"] | return false
    let some ref := w.lookup ["Use","exported"] | return false
    return c.1 == ref.1 && d.development.claims.map Claim.run == [true, true, false, true]

#guard [Surface.Target.hol, .isabelle].all fun t => (continued t).toOption == some true

#guard both "type t 'a = None | Some of 'a
  let f x = match x with None -> true | _ -> false end
  assert a : f (None : t bool) assert b : f (Some (true,false))" [true, false]

-- A later arm fixes the other parameter of the scrutinee. The incoming
-- type parameter is rigid and the two x binders are distinct.
#guard both "type alt 'a 'b = L of 'a | R of 'b
  val get : forall 'a. 'a -> 'a
  let get x = match L x with L x -> x | R y -> y end
  assert a : get true
  assert b : match R false with L x -> x | R y -> y end" [true, false]

#guard both "let first d = function [] -> d | x :: _ -> x end
  let select xs = match xs with [] -> [] | [v] -> [v] | (_ :: _ as rest) -> rest end
  assert a : first true (select [])
  assert b : first true (select [false;true])" [true, false]

-- A local match has no result hint. Its second arm fixes the element
-- type of the empty list in the first one.
#guard both "assert a : let xs = match false with true -> [] | false -> [true] end in
    match xs with h :: _ -> h | [] -> false end" [true]

#guard both "let applyMiddle f (x,y,z) = f y
  let second (x,y) = y
  assert a : applyMiddle second (true,(false,true),false)
  assert b : second (true,false)" [true, false]

-- Tuple.curry and its assertion from Lem 3802cb0, library/tuple.lem:48–56.
-- The test supplies ordinary Boolean operations. See NOTICES/Lem/LICENSE.
#guard both "
val (&&) : bool -> bool -> bool let (&&) a b = if a then b else false
val (=) : bool -> bool -> bool let (=) a b = if a then b else if b then false else true
val curry : forall 'a 'b 'c. ('a * 'b -> 'c) -> ('a -> 'b -> 'c)
let inline curry f v1 v2 = f (v1, v2)
assert curry_1 : (curry (fun (x,y) -> x && y) true false = false)" [true]

-- A local lambda shadows the outer a and uses f at a rigid type.
#guard both "val keep : forall 'a. ('a -> bool) -> 'a -> bool
  let keep f a = let test = fun (a,b) -> if b then f a else false in test (a,true)
  assert pos : keep (fun (x:bool) -> x) true
  assert neg : keep (fun (x:bool) -> x) false" [true, false]

#guard rejects "assert bad : let test = fun (a,a) -> if a then true else false in test (true,true)"
#guard rejects "assert bad : let test = fun (true,a) -> if a then true else false in test (true,true)"
#guard rejects "assert bad : let test = fun (a,b) -> if a then true else false in true"

-- Even unreachable arms constrain the common type, and all arms must
-- still pass scope, linearity, coverage and source grouping checks.
#guard rejects "let f x = match x with _ -> false | (a,b) -> [a] end"
#guard rejects "let f xs = match xs with h :: _ -> h | [] -> h end"
#guard rejects "let f x = match x with (a,a) -> a end"
#guard rejects "let f x = match x with (a,b,c) -> b | (x,(y,z)) -> y end"
#guard rejects "type box 'a = Empty | Full of 'a let f x = match x with Full y -> y end"
#guard rejects "let f x = match x with (a,b) -> a a end"

-- The inferred source key of the computed result selects the instance.
-- Its generalized Core product is identical for the two bodies.
private def tags := "class (Tag 'a) val tag : 'a -> bool end
  instance forall 'a 'b. (Tag ('a * 'b)) let tag x = false end
  instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag x = true end
  let dup x = match x with _ -> (x,x,x) end
  assert flat : tag (true,true,true)
  assert nested : tag (true,(true,true))"

#guard both tags [true, false]
private def computed := tags ++ " assert computed : tag (dup true)"
#guard both computed [true, false, true]
#guard both (computed.replace "(x,x,x)" "(x,(x,x))") [true, false, false]

-- An unconstrained type inside an input cannot be generalized away.
#guard rejects "type box 'a = Empty | Full of 'a
  let f x = match Empty with Empty -> x | Full _ -> x end"
#guard rejects "val f : forall 'a. 'a -> 'a let f x = match x with true -> x | false -> x end"
#guard rejects "type t 'a = None | Some of 'a
  let f x = match x with None -> true | Some y -> missing y end"

-- A rigid annotation fixes just the middle leaf of a nested parameter.
-- Other leaves generalize independently, even when a leaf is unused.
private def partialType := lem_files% ["p.lem" =>
  "let first = fun ((x,(y:nat)),z) -> x"]
private def mixed := lem_standard% partialType .hol
private def firstRef := lem_export% mixed.development ["P", "first"]
  ⟨2, .arr (.prod (.prod (.param 0) .nat) (.param 1)) (.param 0)⟩
private def first (A B : HOL.Pointed) :
    ((A.carrier × Nat) × B.carrier) → A.carrier := lem_at% firstRef [A, B]

example (A B : HOL.Pointed) (x : A.carrier) (n : Nat) (z : B.carrier) :
    first A B ((x,n),z) = x := by lem_rfl

private def num := "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
  val natFromNumeral : numeral -> nat
  instance (Numeral nat) let fromNumeral n = natFromNumeral n end"

private def numbered (t : Surface.Target) (src : String) : Check (List Bool) :=
  (Standard.linkSources t [("num.lem", num), ("test.lem", "open import Num " ++ src)]).map
    fun d => d.development.claims.map Claim.run

-- Two occurrences of 1 in the same input can select different dictionaries.
-- The first row wins on overlap. The other rows still constrain the input.
private def examples := "
  instance (Numeral bool) let fromNumeral n = true end
  let first = fun ((x,(y:nat)),z) -> x
  assert a : first ((true,1),false)
  assert b : first ((false,1),[true])
  assert c : match ((1:nat),true,1) with
    (x,_,(1:nat)) -> true | (_,x,_) -> false end
  assert d : match ((1:nat),true,2) with
    (x,_,(1:nat)) -> true | (_,x,_) -> false end
  assert e : match ((1:nat),true,1) with
    (_,_,(b:bool)) -> b | _ -> false end
  assert f : match ((1:nat),true,1) with
    _ -> false | (_,_,(b:bool)) -> b end"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (numbered t examples).toOption == some [true, false, true, false, true, false]

-- Missing or unconstrained dictionary, conflicting types, different
-- source groups at the same Core type and duplicate pattern variables.
private def invalid := [
  "let f = match ((1:nat),true,1) with (_,_,(b:bool)) -> b end",
  "let f = match ((1:nat),true,1) with (_,_,_) -> true end",
  "let f = match ((1:nat),true,1) with (_,_,(x:nat)) -> true | (_,_,(x:bool)) -> x end",
  "let f = match ((1:nat),true,1) with (_,(y,(x:nat))) -> y end",
  "let first = fun ((x,(y:nat)),x) -> y",
  "let first = fun ((x,(y:missing)),z) -> x",
  "let first = fun ((x,(y:nat)),z) -> (y:bool)"]

#guard invalid.all fun src =>
  (Surface.parseFileNamed "test.lem" src).isOk &&
    [Surface.Target.hol, .isabelle].all (fun t => !(numbered t src).isOk)

-- Lem 3802cb04, tests/backends/pats3.lem:22–57. A constant arm
-- leaves its input free. The first projection fixes only one slot.
private def seventh := lem_files% ["num.lem" => "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
  val natFromNumeral : numeral -> nat
  instance (Numeral nat) let fromNumeral n = natFromNumeral n end", "pats3.lem" => "open import Num
  let test7 z : nat = match z with (x,_) -> x | (_,y) -> 2 | _ -> 3 end"]
private def example7 := lem_standard% seventh .hol
private def ref7 := lem_export% example7.development ["Pats3","test7"]
  ⟨1, .arr (.prod .nat (.param 0)) .nat⟩

example (A : HOL.Pointed) (x : Nat) (y : A.carrier) : (lem_at% ref7 [A]) (x,y) = x := by lem_rfl

private def freeArms := "
  let test4 x = match x with y -> (4:nat) end
  let test6 z : nat = match z with (x,_) -> 1 | (_,y) -> 2 | _ -> 3 end
  let test7 z : nat = match z with (x,_) -> x | (_,y) -> 2 | _ -> 3 end
  let test8 a = match ((2:nat), a) with (x,_) -> x | (_,y) -> 2 | _ -> 3 end
  assert a : match test4 [false] with 4 -> true | _ -> false end
  assert b : match test6 (true,[true]) with 1 -> true | _ -> false end
  assert c : match test7 ((9:nat),true) with 2 -> true | _ -> false end
  assert d : match test8 false with 2 -> true | _ -> false end"

private def uncovered := "let test12 x y z = match (x,y,z) with
  (_,false,true) -> 1 | (false,true,_) -> (2:nat) | (_,_,false) -> 3 end"

-- The three guards from test12 and test15 miss exactly one input.
example (x y z : Bool) :
    ((y = false ∧ z = true) ∨ (x = false ∧ y = true) ∨ z = false) ↔
      (x,y,z) ≠ (true,true,true) := by cases x <;> cases y <;> cases z <;> decide

private def hidden := [
  "let bad x = match [] with _ -> (4:nat) end",
  "let bad z : nat = match z with (x,_) -> x | _ -> false end",
  "let bad z : nat = match z with (x,_) -> x | (_,x) -> missing end",
  "let bad z : nat = match z with (x,x) -> 1 end",
  "let bad z : nat = match z with (_,_,_) -> 1 | (_,(_,_)) -> 2 end",
  "let bad z = match z with _ -> 2 end"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (numbered t freeArms).toOption == some [true,true,false,true] &&
    ((numbered t uncovered).mapError Surface.Diagnostic.message matches .error "pattern coverage unproved") &&
    hidden.all fun src => (Surface.parseFileNamed "test.lem" src).isOk && !(numbered t src).isOk

-- The numeric guard fixes the right slot. It does not constrain the
-- first slot or turn the original parameter into an exhaustive one.
private def formals := "
  let test28 = fun (x, (0:nat)) -> x
  let test39 (x::_) (y:nat) = x+y
  let test53 = fun ((x:nat),_) -> x + x
  assert hit : test28 (true,(0:nat))
  assert miss : test28 (true,(1:nat))
  assert head : match test39 [(2:nat);8] 7 with 9 -> true | _ -> false end
  assert empty : match test39 [] 7 with 0 -> true | _ -> false end
  assert twice : match test53 ((2:nat),false) with 4 -> true | _ -> false end"

private def formalCheck (t : Surface.Target) (optional : Bool) : Check (List Bool) :=
  let add := " val natAdd : nat -> nat -> nat
    class (NumAdd 'a) val (+) : 'a -> 'a -> 'a end
    instance (NumAdd nat) let (+) = natAdd end"
  (parseSources [("num.lem",num ++ add), ("pats3.lem","open import Num " ++ formals)]).bind fun fs =>
  (Standard.prepare t fs).bind fun p =>
    if optional then (linkFilesWith _ _ p.parameterHooks fs).map fun d => d.claims.map Claim.run
    else (linkFilesWith _ _ p.hooks fs).map fun d => d.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ((formalCheck t false).mapError Surface.Diagnostic.message matches .error "pattern coverage unproved") &&
    (formalCheck t true).toOption == some [true,false,true,true,true]

end Silmaril.Logic.Lem.Pattern.Linker.Constraints.Tests
