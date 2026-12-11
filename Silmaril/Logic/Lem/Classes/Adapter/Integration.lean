module

import Silmaril.Logic.Lem.Classes.Adapter.Thms
import Silmaril.Logic.Lem.Elaboration.Unavailable.Defs
meta import Silmaril.Logic.Lem.Elaboration.Unavailable.Defs
import Silmaril.Logic.Lem.Library.Adapter.Defs
import Silmaril.Logic.Lem.Pattern.Linker.Defs
import Silmaril.Logic.Lem.Directives.Linker.Hooks
meta import Silmaril.Logic.Lem.Pattern.Linker.Defs
meta import Silmaril.Logic.Lem.Directives.Linker.Hooks
meta import Silmaril.Logic.Lem.Classes.Adapter.Defs
meta import Silmaril.Logic.Lem.Library.Adapter.Defs

/-! # Overloads with a different component's primitive model and literal checker -/

namespace Silmaril.Logic.Lem.Classes.Adapter.Integration
open Core

private def run (t : Surface.Target) : Elaboration.Check (List Bool) := do
  let D := Library.Scalar.types .unit
  let combined := (Library.Adapter.adapter t .unit).combine (adapter t D) rfl
  let files := [
    ("sized.lem", "open import Num String
      class (Size 'a) val size : 'a -> nat end
      instance (Size string) let size = stringLength end
      val shorter : forall 's. Size 's => 's -> 's -> bool
      let shorter x y = natLess (size x) (size y)"),
    ("string.lem", "val stringLength : string -> nat"),
    ("num.lem", "val natLess : nat -> nat -> bool")]
  let client ← Elaboration.parseSources [("use.lem", "import Sized
    assert utf8 : Sized.shorter \"a\" \"é\"
    assert empty : Sized.shorter \"x\" \"\"
    assert direct : Num.natLess (Sized.size \"\") (Sized.size \"abc\")")]
  (Elaboration.linkSourcesWith _ D combined.hooks files).bind fun b =>
    (Elaboration.linkAfter combined.hooks b.development client).map fun dev => dev.claims.map Elaboration.Claim.run

#guard (run .hol).toOption == some [true, false, true]
#guard (run .isabelle).toOption == some [true, false, true]

private def mixedRun (target : Surface.Target) (src : String) : Elaboration.Check (List Bool) :=
  let D := Library.Scalar.types .unit
  let a := ((Library.Adapter.adapter target .unit).combine (Pattern.Linker.adapter target D) rfl).combine
    (adapter target D) rfl
  let a := a.combine (Directives.Linker.adapter target D) rfl
  (Elaboration.linkSourcesWith _ D a.hooks [("client.lem", src)]).map fun b =>
    b.development.claims.map Elaboration.Claim.run

-- The Core carriers coincide, but the factory keys and results differ.
private def pairTag := "
class (Tag 'a) val tag [`alias`] : 'a -> bool end
instance forall 'a 'b. (Tag ('a * 'b)) let tag x = false end
"
private def tripleTag := "
instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag x = true end
"
private def tags := pairTag ++ tripleTag ++ "
instance forall 'a. Tag 'a => (Tag (list 'a))
  let tag xs = match xs with [] -> false | x :: _ -> tag x end
end
class (Right 'a) val right : 'a -> bool end
instance forall 'a 'b. Tag 'a => (Right ('b * 'a))
  let right xy = match xy with (_,y) -> tag y end
end
val both : forall 'a. Tag 'a => 'a -> 'a -> bool
let both x y = tag x
val other : forall 'a. Tag 'a => 'a -> list 'a -> bool
let other x y = tag x
val boxed : forall 'a. Tag 'a => (bool * 'a) -> bool
let boxed (decision, x) = tag x
"

private def tagUses := "
let flat = tag (true,true,true)
let nested = alias (true,(true,true))
assert p : flat
assert q : nested
assert l : tag [(true,true,true)]
assert r : tag [(true,(true,true))]
assert a : right (false,(true,true,true))
assert b : right (false,(true,(true,true)))
assert c : both (true,true,true) (false,true,false)
assert direct : other (true,true,true) [(true,true,true)]
assert indirect : other (true,(true,true)) [(true,(true,true))]
assert pair : boxed (true,(true,true))
assert more : boxed (true,(true,true,true))
"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (mixedRun t (tags ++ tagUses)).toOption == some [true,false,true,false,true,false,true,true,false,false,true] &&
  !(mixedRun t (pairTag ++ "assert bad : tag (true,true,true)")).isOk &&
  (mixedRun t (tags ++ "let x = (true,true,true) assert inferred : tag x")).toOption == some [true] &&
  (mixedRun t (tags ++ "let x = (true,(true,true)) assert inferred : tag x")).toOption == some [false] &&
  !(mixedRun t (tags ++ "assert bad : boxed (true,true,true)")).isOk &&
  !(mixedRun t (tags ++ "assert bad : both (true,true,true) (true,(true,true))")).isOk &&
  !(mixedRun t (tags ++ "assert bad : other (true,true,true) [(true,(true,true))]")).isOk &&
  !(mixedRun t (tags ++ "assert bad : tag [(true,true,true);(true,(true,true))]")).isOk

private def pairs := "
class (Ord 'a)
  val (<) : 'a -> 'a -> bool
  val (<=) : 'a -> 'a -> bool
end
instance (Ord bool)
  let (<) x y = match x with true -> false | false -> y end
  let (<=) x y = if x then y else true
end
let inline (&&) x y = if x then y else false
let inline (||) x y = if x then true else y
let pairLess (x1, x2) (y1, y2) = (x1 < y1) || ((x1 <= y1) && (x2 < y2))
val pairLessEq : forall 'a 'b. Ord 'b, Ord 'a => ('a * 'b) -> ('a * 'b) -> bool
let pairLessEq (x1, x2) (y1, y2) = (x1 < y1) || ((x1 <= y1) && (x2 <= y2))
instance forall 'a 'b. Ord 'a, Ord 'b => (Ord ('a * 'b))
  let (<) = pairLess
  let (<=) = pairLessEq
end
assert first : (false, true) < (true, false)
assert second : (true, false) < (true, true)
assert equal : (true, true) <= (true, true)
assert reversed : (true, false) < (false, true)
let inline via f = f
let indirect = via (<)
assert partial : indirect false true
let tripleLess (x1, x2, x3) (y1, y2, y3) = (x1, (x2, x3)) < (y1, (y2, y3))
assert last : tripleLess (true, true, false) (true, true, true)
assert tie : tripleLess (true, true, false) (true, true, false)
let tripleGreater x y = tripleLess y x
assert swapped : tripleGreater (true, true, true) (true, true, false)
"

private def inactive := "
class (C 'a) val {ocaml} hidden : 'a -> bool end
instance (C bool) let hidden x = x end
instance forall 'a. C 'a => (C (list 'a)) let hidden xs = hidden false end
"

private def twins := "
class (L 'a) val left : 'a -> bool end
class (R 'a) val right : 'a -> bool end
instance (L bool) let left x = x end
instance (R bool) let right x = false end
val both : forall 'x. R 'x, L 'x => 'x -> bool
let both x = match left x with true -> right x | false -> true end
assert first : both true
assert second : both false
"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (mixedRun t pairs).toOption == some [true, true, true, false, true, true, false, true] &&
  !(mixedRun t (pairs ++ "assert bad : tripleGreater (true, (true, true)) (true, (true, false))")).isOk &&
  (mixedRun t twins).toOption == some [false, true] &&
  (mixedRun t inactive).isOk &&
  !(mixedRun t (inactive ++ "assert no : hidden true")).isOk &&
  !(mixedRun t (inactive ++ "class (D 'a) val active : 'a -> bool end
      instance (D bool) let active x = hidden x end")).isOk

#guard !(mixedRun .hol (pairs ++ "assert bad : tripleLess (true, (true, false)) (true, (true, true))")).isOk
#guard !(mixedRun .hol (twins.replace "R 'x, L 'x =>" "L 'x =>")).isOk
#guard !(mixedRun .hol (pairs.replace "false -> y end" "false -> (y : nat) end")).isOk
#guard !(mixedRun .hol (pairs.replace "Ord ('a * 'b)" "Ord ('b * 'b)")).isOk

-- Set.lem defines the (NIN) specification at its ASCII spelling.
-- The plain alias needs the mixed pattern checker, the inline alias
-- forwards its dictionary. Neither creates a second symbol.
private def aliases := "
class (SetType 'a) val accepts : 'a -> bool end
instance (SetType bool) let accepts x = x end
val (IN) [`member`] : forall 'a. SetType 'a => 'a -> bool -> bool
let member e s = match s with true -> accepts e | false -> false end
val (NIN) [`notMember`] : forall 'a. SetType 'a => 'a -> bool -> bool
let inline notMember e s = if e IN s then false else true
assert a : true IN true
assert b : member false true
assert c : true NIN false
assert d : notMember true true
"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (mixedRun t aliases).toOption == some [true, false, true, false] &&
  !(mixedRun t (aliases ++ "let (IN) e s = s")).isOk &&
  !(mixedRun t (aliases.replace "true -> accepts e" "true -> e")).isOk

/-- The SetType and MapKeyType forwarding pattern from the pinned
library. Neither comparator is available to prover clients. -/
private def forwarding := "
class (SetType 'a) val {ocaml;coq} setElemCompare : 'a -> bool end
instance (SetType bool) let setElemCompare x = match x with true -> false | false -> true end end
class (MapKeyType 'a) val {ocaml;coq} mapKeyCompare : 'a -> bool end
default_instance forall 'a. SetType 'a => (MapKeyType 'a)
  let mapKeyCompare = setElemCompare
end
val accepts : forall 'a. MapKeyType 'a => 'a -> bool
let accepts x = true
assert present : accepts false
"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (mixedRun t forwarding).toOption == some [true] &&
  !(mixedRun t (forwarding ++ "assert inaccessible : mapKeyCompare true")).isOk &&
  !(mixedRun t (forwarding ++ "assert missing : accepts [true]")).isOk &&
  !(mixedRun t (forwarding.replace "SetType 'a =>" "")).isOk &&
  !(mixedRun t (forwarding.replace "let mapKeyCompare = setElemCompare" "let mapKeyCompare = false")).isOk

-- On a target retaining the fields, the same declaration computes.
#guard (mixedRun .ocaml (forwarding ++ "assert observes : mapKeyCompare true")).toOption == some [true, false]

-- The default SetType instance refers to a comparison with an
-- explicitly empty representation on both prover targets.
private def unimplemented := "
val defaultCompare [`cmp`] : forall 'a. 'a -> 'a -> bool
declare hol target_rep function defaultCompare =
declare isabelle target_rep function defaultCompare =
declare ascii_rep function cmp = `another`
"

private def selectedDefault := "
import Missing
class (SetType 'a)
  val {ocaml;coq} setElemCompare : 'a -> 'a -> bool
end
default_instance forall 'a. (SetType 'a)
  let setElemCompare = Missing.another
end
val accepts : forall 'a. SetType 'a => 'a -> bool
let accepts x = true
assert has_default : accepts false
"

private def typeOnly (t : Surface.Target) (lib client : String) : Bool :=
  let D := TypeModel.unit
  let a := (Elaboration.Unavailable.adapter t D).combine (adapter t D) rfl
  let ss := [("missing.lem", lib), ("client.lem", client)]
  ((Elaboration.linkSourcesWith _ D a.hooks ss).toOption).any fun b =>
    (b.development.world.lookup ["Missing", "defaultCompare"]).isNone &&
      b.development.claims.map Elaboration.Claim.run == [true]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  typeOnly t unimplemented selectedDefault &&
  typeOnly t unimplemented (selectedDefault.replace "Missing.another" "Missing.cmp") &&
  !typeOnly t (unimplemented.replace "'a -> 'a" "bool -> 'a") selectedDefault &&
  !typeOnly t unimplemented (selectedDefault.replace "{ocaml;coq} " "") &&
  !typeOnly t unimplemented (selectedDefault ++ "let escape = Missing.defaultCompare")

private def numbers (target : Surface.Target) (num client : String) : Elaboration.Check (List Bool) :=
  let D := Library.Scalar.types .unit
  let a := (adapter target D).combine (Library.Adapter.adapter target .unit) rfl
  let part := Elaboration.Component.left (D := D) (a := rules target) (b := Library.Adapter.rules target .unit) rfl
  let lib := Elaboration.Component.right (D := D) (a := rules target) (b := Library.Adapter.rules target .unit) rfl
  let hooks := (numerals part lib rfl).orElse a.hooks
  (Elaboration.linkSourcesWith _ D hooks [("client.lem", client), ("num.lem", num)]).map fun b =>
    b.development.claims.map Elaboration.Claim.run

private def num := "
class inline ( Numeral 'a )
  val fromNumeral : numeral -> 'a
end
val natFromNumeral : numeral -> nat
instance (Numeral nat)
  let fromNumeral n = natFromNumeral n
end
type integer
val integerFromNumeral : numeral -> integer
instance (Numeral integer)
  let fromNumeral n = integerFromNumeral n
end
val integerLess : integer -> integer -> bool
val natLess : nat -> nat -> bool
val natAdd : nat -> nat -> nat
class (NumAdd 'a) val (+) : 'a -> 'a -> 'a end
instance (NumAdd nat) let (+) = natAdd end
class (Ord 'a) val (<) : 'a -> 'a -> bool end
instance (Ord nat) let (<) = natLess end
"

private def useNum := "
open import Num
let fromNumeral x = false
val n : nat
let n = 3 + 7
assert small : 9 < n
assert big : n < 10
assert unbounded : integerLess 12345678901234567890 12345678901234567891
val threshold : forall 'a. Ord 'a => 'a -> 'a -> bool
let threshold x y = if x < y then natLess 7 n else false
assert nested : threshold (1 : nat) 3
"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (numbers t num useNum).toOption == some [true, false, true, true] &&
  (numbers t num "open import Num instance (Numeral bool) let fromNumeral x = true end
    assert custom : (42 : bool)").toOption == some [true]

#guard !(numbers .hol num "import Num assert no : (42 : bool)").isOk
#guard !(numbers .hol num "val n : nat let n = 1").isOk
#guard !(numbers .hol num "open import Num assert ambiguous : 1 < 2").isOk
#guard !(numbers .hol (num.replace "class inline" "class") "import Num val n : nat let n = 1").isOk

private def constrainedLiteral := "
open import Num
class (Make 'a) val make : bool -> 'a end
instance (Make bool) let make x = x end
instance forall 'a 'b. Make 'b => (Numeral ('a -> 'b))
  let fromNumeral n x = make true
end
val f : forall 'a. Make 'a => bool -> 'a
let f = 7
assert throughDictionary : (f false : bool)
"

#guard (numbers .hol num constrainedLiteral).toOption == some [true]
#guard !(numbers .hol num (constrainedLiteral.replace "Make 'a => bool" "bool")).isOk

end Silmaril.Logic.Lem.Classes.Adapter.Integration
