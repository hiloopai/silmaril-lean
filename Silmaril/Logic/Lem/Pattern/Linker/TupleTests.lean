module

public import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Logic.Lem.Pattern.Linker.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Tuple patterns in the standard whole-file linker -/

namespace Silmaril.Logic.Lem.Pattern.Linker.TupleTests
open Elaboration

public def run (ss : Sources) (t := Surface.Target.hol) : Check (List Bool) :=
  (Standard.linkSources t ss).map fun d => d.development.claims.map Claim.run

-- The literal notation certifies the parse. Both rows match and would return
-- different values, so kernel replay checks ordering as well as projection.
open scoped Shallow

private def flat := lem_files% ["t.lem" => "let (a,b,c) = (false,true,false)
  assert p : match (a,b,c) with (false,y,_) -> y | (_,_,z) -> z end"]

example : ((Standard.linkFiles .hol flat.val).toOption.map
    fun d => d.2.claims.map Claim.run) = some [true] := by lem_rfl

-- A leading comparator parameter and a heterogeneous product, as in Basic_classes.
private def source := lem_files% ["tuple.lem" =>
  "val applyMiddle : forall 'a 'b 'c 'd. ('b -> 'd) -> ('a * 'b * 'c) -> 'd
   let applyMiddle f (x,y,z) = f y"]
private def linked := lem_standard% source .hol
private def ref := lem_export% linked.development ["Tuple", "applyMiddle"]
  ⟨4, .arr (.arr (.param 1) (.param 3)) (.arr (.prod (.param 0) (.prod (.param 1) (.param 2))) (.param 3))⟩
private def applyMiddle (A B C D : HOL.Pointed) :
    (B.carrier → D.carrier) → A.carrier × B.carrier × C.carrier → D.carrier :=
  lem_at% ref [A, B, C, D]
example (A B C D : HOL.Pointed) (f : B.carrier → D.carrier) (x : A.carrier) (y : B.carrier) (z : C.carrier) :
    applyMiddle A B C D f (x, y, z) = f y := by lem_rfl

private def library := ("base.lem", "type ordering = LT | EQ | GT
  let orderingIsLess r = (match r with LT -> true | _ -> false end)
  let orderingIsGreater r = (match r with GT -> true | _ -> false end)
  let orderingIsEqual r = (match r with EQ -> true | _ -> false end)
  let boolCompare b1 b2 = match (b1, b2) with
    | (true, true) -> EQ
    | (true, false) -> GT
    | (false, true) -> LT
    | (false, false) -> EQ
  end")

private def client := ("use.lem", "open import Base module B = Base
  let accepts x y = match (y, x) with (B.GT, false) -> true | _ -> false end
  let (lt, eq, gt) = (boolCompare false true, boolCompare false false, boolCompare true false)
  assert a : orderingIsLess lt
  assert b : orderingIsEqual eq
  assert c : orderingIsGreater gt
  assert d : orderingIsEqual (boolCompare true true)
  assert e : accepts false gt
  assert f : accepts false lt")

#guard (run [client, library] .hol).toOption == some [true, true, true, true, true, false]
#guard (run [client, library] .isabelle).toOption == some [true, true, true, true, true, false]

-- The generated views interpret the imported ordering constructors. Each
-- cmp in the constrained body must use its own dictionary under the binders.
private def methods := ("methods.lem", "open import Base
  class (Cmp 'a) val cmp : 'a -> 'a -> ordering end
  instance (Cmp bool) let cmp = boolCompare end
  type flip = Down | Up
  instance (Cmp flip)
    let cmp x y = match (x, y) with (Down, Up) -> GT | (Up, Down) -> LT | _ -> EQ end
  end
  val lex : forall 'a 'b. Cmp 'a, Cmp 'b =>
    ('a * bool * 'b) -> ('a * bool * 'b) -> ordering
  let lex (a, _, b) (x, _, y) =
    match cmp a x with LT -> LT | GT -> GT | EQ -> cmp b y end
  let (lo, hi, again) = (false, true, false)
  assert left : orderingIsLess (lex (lo,lo,Down) (hi,lo,Up))
  assert right : orderingIsGreater (lex (lo,lo,Down) (again,hi,Up))
  assert ignore : orderingIsEqual (lex (hi,lo,Up) (hi,hi,Up))")

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run [library, methods] t).toOption == some [true, true, true] &&
  !(run [library, (methods.1, methods.2.replace "GT -> GT | " "")] t).isOk &&
  !(run [library, (methods.1, methods.2.replace "Cmp 'a, Cmp 'b =>" "Cmp 'a =>")] t).isOk

private def values (src : String) := (run [("test.lem", src)]).toOption

-- A flat pattern can contain an explicitly grouped product or a whole product
-- bound by one name. The final component need not have an atomic type.
#guard values "val take : forall 'a 'b. ('a * bool * 'b) -> 'b
  let take (x, _, y) = y
  let (a, (b,c), d, e, f, g) = (false, (true,false), true, false, true, (false,true))
  assert x : take (a, c, d) assert y : e assert z : f
  assert last : match g with (x,y) -> if x then a else b end" == some [true, false, true, true]

#guard values "type t = Stop | Item of bool
  let pick (x,y,z) = match (z,x,y) with
    | (Item v, true, [false]) -> v | _ -> false end
  assert yes : pick (true, [false], Item true)
  assert no : pick (false, [false], Stop)" == some [true, false]

#guard values "type t = A | B
  let f = function A -> false | B -> true end
  assert yes : f B assert no : f A" == some [true, false]

-- The local alias A shadows the constructor in the first row. Only the
-- second row determines the type of x. The earlier row still wins.
#guard values "type t = A | B
  assert a : let (_ as A) = true in
    (fun x -> match x with A -> A | true -> false end) true" == some [true]

private def rejects (src reason : String) : Bool :=
  match run [("test.lem", src)] with
  | .error e => e.message.contains reason
  | .ok _ => false

#guard rejects "let f x y = match (x,y) with (true,true) -> false end" "coverage"
#guard rejects "let f x = match x with _ -> false | true -> missing end" "unbound"
#guard rejects "let f x = match x with (true,false,true) -> true | (y,_,y) -> false end" "duplicate"
#guard rejects "let f x x = match x with false -> true | true -> false end" "duplicate"
#guard rejects "let f x = let x = true in match x with true -> true | _ -> false end" "parameter"
#guard rejects "type a = A | B type b = C | D
  let f x = match x with A -> true | C -> false | _ -> false end" "mismatch"
#guard rejects "type t 'a = None | Some of 'a
  let f x = match x with None -> true | _ -> false end" "parameter"
-- These arities all survive in source, even when their Core types agree.
#guard rejects "val f : ((bool * bool) * bool) -> bool let f (x,y,z) = y" "arity"
#guard rejects "val f : (bool * (bool * bool)) -> bool let f (x,y,z) = y" "arity"
#guard rejects "val f : (bool * bool * bool) -> bool let f = function (x,(y,z)) -> y end" "arity"
#guard rejects "let f ((x,y,z) : bool * (bool * bool)) = y" "arity"
#guard rejects "let (a,b,c) = (true,(false,true))" "arity"
#guard rejects "assert p : match (true,(false,true)) with (x,y,z) -> y end" "arity"
#guard rejects "assert p : let ((x,y),z) = ((true,false,true),true) in z" "arity"

-- The scrutinee supplies no grouping. Rows must agree even after a
-- wildcard, under the same constructor or field, and across list elements.
public def conflicts : List String := [
  "let pick x = match x with
     (true,false,true) -> false | _ -> true | (a,(b,c)) -> b end",
  "let pick = function (true,(false,true)) -> false | (t : bool * bool * bool) -> true end",
  "let pick xs = match xs with [(true,false,true)] -> true | (_,(_,x)) :: _ -> x | [] -> false end",
  "type t = Stop | Data of (bool * bool * bool)
   let pick x = match x with Data (true,false,true) -> true | Data (_,(_,x)) -> x | Stop -> false end",
  "type t = <| flag : bool; pos : bool * bool * bool |>
   val pick : t -> bool
   let pick x = match x with <| pos = (_,true,_) |> -> true | <| pos = (_,(b,_)) |> -> b end",
  "class (Cmp 'a) val cmp : 'a -> 'a -> bool end
   val pick : forall 'a. Cmp 'a => ('a * bool * bool) -> bool
   let pick x = match x with (a,true,_) -> cmp a a | (b,(_,y)) -> cmp b b end",
  "let (((a : bool * bool * bool), b) : ((bool * (bool * bool)) * bool)) = ((true,(false,true)),false)"]

#guard [Surface.Target.hol, .isabelle].all fun t => conflicts.all fun src =>
  match run [("test.lem", src)] t with
  | .error e => e.message == "pattern tuple arity mismatch"
  | .ok _ => false

#guard rejects "val f : list (bool * bool * bool) -> bool
  let f = function (_,(_,x)) :: _ -> x | [] -> false end" "arity"

#guard values "type t = Flat of (bool * bool * bool) | Nested of (bool * (bool * bool))
  let pick x = match x with Flat (_,y,_) -> y | Nested (_,(y,_)) -> y end
  assert a : pick (Flat (false,true,false))
  assert b : pick (Nested (true,(false,true)))" == some [true, false]

#guard values "let pick xs = match xs with
  [(true,false,true)] -> false | (_,b,_) :: rest -> b | [] -> false end
  assert a : pick [(false,true,false)]
  assert b : pick [(true,false,true)]" == some [true, false]

end Silmaril.Logic.Lem.Pattern.Linker.TupleTests
