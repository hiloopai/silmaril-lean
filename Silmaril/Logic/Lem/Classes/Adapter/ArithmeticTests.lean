module

import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Qualified functions and arithmetic determined by source annotations

Examples from tests/backends/{exps,coq_exps_test}.lem at reMs Lem
3802cb04 (NOTICES/Lem/LICENSE), with a minimal arithmetic library. -/

namespace Silmaril.Logic.Lem.Classes.Adapter.ArithmeticTests
open Core Elaboration
open scoped Shallow

private def source := lem_files% ["num.lem" =>
  "class (NumAdd 'a) val (+) : 'a -> 'a -> 'a end",
  "exps.lem" => "open import Num let test3 = function | (x,y) -> x + y end"]
private def linked := lem_standard% source .hol
private def ref := lem_export% linked.development ["Exps","test3"]
  ⟨1, .arr (.prod (.arr (.param 0) (.arr (.param 0) (.param 0))) .bool)
     (.arr (.prod (.param 0) (.param 0)) (.param 0))⟩
private def test3 (A : HOL.Pointed) :
    ((A.carrier → A.carrier → A.carrier) × Bool) → (A.carrier × A.carrier) → A.carrier :=
  lem_at% ref [A]

theorem test3_applies (A : HOL.Pointed) (add : A.carrier → A.carrier → A.carrier)
    (b : Bool) (x y : A.carrier) : test3 A (add,b) (x,y) = add x y := by lem_rfl

private def num := "
  class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
  val natFromNumeral : numeral -> nat
  instance (Numeral nat) let fromNumeral n = natFromNumeral n end
  val natLess : nat -> nat -> bool
  val natAdd : nat -> nat -> nat
  class (NumAdd 'a) val (+) : 'a -> 'a -> 'a end
  instance (NumAdd nat) let (+) = natAdd end"

private def lib := "val (::) : forall 'a. 'a -> list 'a -> list 'a"

private def run (t : Surface.Target) (src : String) : Check (List Bool) :=
  (Standard.linkSources t [("num.lem", num), ("list.lem", lib),
    ("test.lem", "open import Num List " ++ src)]).map fun d => d.development.claims.map Claim.run

private def expressions := "
  type t2 = <| f1 : nat ; f2: bool |>
  let test3 = function | (x,y) -> x + y end
  let m = 1::(2:nat)::[3;4;5;]
  let test11 = <| f1 = 1; f2 = true |>
  let test12 = <| f1 = 2; f2 = false; |>
  let test13 = test11.f1 + test12.f1
  let z = let f x = (x, (x + (1:nat)), (x + 3)) in f 1
  let test22 = let f (x,y) z = x + y + z in f (1,2) (3:nat)
  assert arm : match (test3 ((1:nat),2),test22) with (3,6) -> true | _ -> false end
  assert cons : match m with [a;b;c;d;e] -> natLess a b | _ -> false end
  assert fields : match test13 with 3 -> false | _ -> true end
  assert groups : match z with (1,2,4) -> true | _ -> false end
  assert scoped : let x = false in let f x = x + (1:nat) in natLess 1 (f 1)"

-- The visible operator returns a scalar. A built-in list hint would
-- contradict this type and the result would use the wrong operation.
private def shadow := "
  class (Next 'a) val (::) : 'a -> 'a -> 'a end
  instance (Next nat) let (::) x y = y end
  let n = 1::(2:nat)::3
  assert bound : natLess 2 n"

-- The same local function can select Bool instead of nat from an
-- ascription in its continuation. The noncommutative (+) exposes order.
private def alternative := "
  instance (Numeral bool) let fromNumeral n = true end
  instance (NumAdd bool) let (+) x y = x end
  let v = let f (x,y) z = x + y + z in f (1,2) (false:bool)
  assert chosen : v"

private def invalid := [
  "let bad = 1::2::[]",
  "let bad = 1::(2:nat)::[false]",
  "let bad = function | (x,x) -> x + x end",
  "let bad = let f (x,y) z = x + y + z in f (1,2) 3",
  "let bad = let f (x,y) z = x + y + z in f (1,true) (3:nat)",
  "let bad = let f x = (x, (x + (1:nat)), (x + true)) in f 1",
  "let bad = let f x = (x, (x + (1:bool)), (x + 3)) in f 1",
  "let bad = let f x = (x, (x + (true:nat)), (x + 3)) in f 1",
  "let bad = let f x = (x, (x + (1:nat)), (x + 3)) in (f 1 : nat * (nat * nat))",
  "let arm = function | (x,y) -> x + y end assert bad : arm (true,false)"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t expressions).toOption == some [true, true, false, true, true] &&
    (run t alternative).toOption == some [true] &&
    (run t shadow).toOption == some [true] &&
    invalid.all fun src => (Surface.parseFileNamed "test.lem" src).isOk && !(run t src).isOk

end Silmaril.Logic.Lem.Classes.Adapter.ArithmeticTests
