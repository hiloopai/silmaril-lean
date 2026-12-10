module

import Silmaril.Logic.Lem.Sugar.Adapter.Standard
meta import Silmaril.Logic.Lem.Sugar.Adapter.Standard

/-! # Higher expressions through the ordinary Lem source and import pipeline -/

namespace Silmaril.Logic.Lem.Sugar.Adapter.Tests
open Core Elaboration

private abbrev carriers := TypeModel.unit.bind Sets.head Sets.meaning
private def component := standard .hol (Sets.realizes_bind TypeModel.unit)
private def main := component.hooks

private def results (sources : Sources) : Check (List Bool) :=
  (linkSourcesWith _ _ main sources).map fun d => d.development.claims.map Claim.run

private def base := ("base.lem", "let id x = x
  let nil = []
  val empty : set bool let empty = {}
  val keep : set bool -> set bool let keep s = {y | forall (y IN s) | y}
  let both = {true; false; true}
  let only = {x | x}
  let neg b = if b then false else true
  let inverse = {neg x | x}
  let xs = [[true; false]; []; [true; true]]")

private def user := ("use.lem", "open import Base module B = Base
  val seq : list bool let seq = [y | forall (xs MEM B.xs) (y MEM xs) | true]
  let shadows x = x
  assert elements : exists (x IN keep both). x
  assert one : forall (x IN id only). x
  assert opposite : exists (x IN inverse). x
  assert vacuous : forall (x IN empty). x
  assert missed : exists (true MEM [false]). true
  assert some : exists (x MEM seq). neg x
  assert all : forall x. shadows x
  assert local : let x = false in exists (y IN {x | true}). y
  assert nil : forall ((x:bool) MEM nil). false
  assert implicit : forall (x IN {x | forall x | x}). x")

#guard (results [user, base]).toOption == some [true, true, false, true, false, true, false, false, true, true]

-- The later domain constrains an earlier unrestricted name. The predicate
-- can determine the element type even for an empty restricted domain.
#guard (results [("mixed.lem", "assert a : exists x (y MEM [x]). y
  assert b : forall (x IN {false}) y. if x then y else true
  assert c : forall (x MEM []). x
  assert d : exists (x IN {}). x
  let all = {(x:bool) | true}
  assert e : forall (y IN all). y
  let empty = [x | forall (x MEM []) | x]
  assert f : exists (x MEM empty). x")]).toOption == some [true, true, true, false, false, false]

-- The recursive truth table observes both components at every depth.
#guard (results [("pairs.lem",
  "let triples = {((a,b),c) | forall (a MEM [true;true]) (b IN {false}) (c IN {true}) | true}
   assert hit : exists (((true,false),true) IN triples). true
   assert miss : exists (((false,false),true) IN triples). true
   assert tail : exists (((true,false),false) IN triples). true")]).toOption == some [true, false, false]

-- The spelling of a Bool operator alone cannot certify its truth table.
#guard (results [("bool.lem", "let not x = x"),
  ("use.lem", "open import Bool assert a : exists (x MEM [false]). not x")]).toOption == some [false]

private def exportedList {r inputs} (d : DevelopmentWith r carriers inputs) (key : String) :
    Check (List Bool) := do
  let name := fun s => ({span := default, val := s} : Surface.Name)
  let e ← d.exported ⟨name "Use", [name key]⟩ (.list .bool)
  let _ := d.world.types
  return e.term.value d.world.runtime Fin.elim0

private def resume : Check (List Bool) :=
  (linkSourcesWith _ _ main [base]).bind fun d =>
    (parseSources [user]).bind fun fs =>
      (linkAfter main d.development fs).bind fun result => exportedList result "seq"

#guard resume.toOption == some [true, false, true, true]

-- No equality or full quantifier on 'a is required. A later literal
-- determines the type of the earlier []. Each domain sees the outer x.
#guard (results [("a.lem", "val empty : forall 'a. set 'a let empty = {}
  val any : forall 'a. 'a -> 'a -> ('a -> bool) -> bool
  let any x y p = exists (x IN ({x;y;x} : set 'a)). p x"),
  ("b.lem", "import A
  let id x = x
  assert hit : A.any false true id
  assert miss : A.any false false id
  assert nil : forall ((x:bool) IN A.empty). false
  assert last : exists (xs IN {[];[true]}) (x MEM xs). x
  assert skip : forall ([x] IN {[true;false];[];[true]}). x
  assert absent : exists (false IN ({true;true})). true")]).toOption ==
    some [true, false, true, true, true, false]

-- Use exported first-class sets over infinite types as characteristic
-- predicates, without enumerating those types or assuming a numeral instance.
private def observeSets : Check (List Bool) :=
  (linkSourcesWith _ _ main [
    ("a.lem", "val pick : nat -> nat -> (nat -> bool) -> set (nat * list nat)
      let pick x y p = {(z,xs) | forall (z IN {x;y;x}) (xs MEM [[z;y];[y;z]]) | p z}
      let lists = {[];[true;false];[true;true]}"),
    ("b.lem", "import A let pick = A.pick let lists = A.lists")]).bind fun linked => do
    let d := linked.development
    let _ := carriers
    let name := fun s => ({span := default, val := s} : Surface.Name)
    let pair := Ty.prod .nat (.list .nat)
    let e ← d.exported ⟨name "B", [name "pick"]⟩ (.arr .nat (.arr .nat (.arr (.arr .nat .bool) (Sets.ty pair))))
    let ls ← d.exported ⟨name "B", [name "lists"]⟩ (Sets.ty (.list .bool))
    let M : Model d.world.frag := d.world.runtimeAt d.files.extension.types_eq
    let member := fun a v => cast (Sets.carrier (Sets.realizes_bind TypeModel.unit) Fin.elim0 a) v
    let pick : Nat → Nat → (Nat → Bool) → Val Fin.elim0 (Sets.ty pair) := e.term.value M Fin.elim0
    let p : Nat × List Nat → Bool := member pair (pick 4 9 (· == 4))
    let q : List Bool → Bool := member (.list .bool) (ls.term.value M Fin.elim0)
    return [p (4,[4,9]), p (4,[9,4]), p (9,[9,9]), p (4,[9]), p (4,[4,4]),
      q [], q [true], q [true,false], q [false,true], q [true,true], q [true,false,false]]

#guard observeSets.toOption == some [true, true, false, false, false, true, false, true, false, true, false]

private def fails (src reason : String) : Bool :=
  match results [("test.lem", src)] with
  | .ok _ => false
  | .error d => d.message.contains reason && d.span.start.file == "test.lem"

#guard fails "let s = {true} assert p : s true" "non-function"
#guard fails "val f : bool -> bool let f = {true}" "type mismatch"
#guard fails "let f x = if x then true else false assert p : exists (x IN f). x" "IN requires a set"
#guard fails "let s = [x | forall (x IN {true}) | x]" "requires MEM"
#guard fails "assert p : exists (x MEM [x]). true" "unbound"
#guard fails "assert p : forall (x MEM [true]) (x MEM [x]). x" "duplicate"
#guard fails "val s : set bool let s = {x | y}" "unbound"
#guard fails "val s : set nat let s = {x | true}" "full quantification"
#guard fails "let s = {true; [false]}" "expected"
#guard fails "assert a : exists (x IN {true;missing}). x" "unbound"
#guard fails "assert a : exists (x IN ({true} : list bool)). x" "annotation mismatch"
#guard fails "val f : set nat -> bool let f s = exists (x IN s). true" "full quantification"
#guard fails "let s = do Missing in [true] end" "unary t"

/-- A test-only declaration component publishes exactly the list alias.
Both operations are ordinary polymorphic definitions from the input file. -/
private def listAlias : Surface.DeclNode → Bool
  | .types [⟨x, [.ty v], none, .abbrev ⟨_, .app p [⟨_, .var a⟩]⟩⟩] =>
    x.val == "t" && components p == ["list"] && v.val == a
  | _ => false

private def publish (s : Scope) : Publication := { types := [⟨s.path, "t", 1, 0⟩] }

private def aliases : Rules where
  target := .hol
  declaration w s d p v := listAlias d.val = true ∧ p = publish s ∧ v = w

private def aliasAdapter : Elaboration.Adapter aliases carriers := fun r c => {
  plan _ s d := if listAlias d.val then some (.ok (publish s)) else none
  install w hr _ s d p _ :=
    if h : listAlias d.val = true ∧ p = publish s then
      some (.ok ⟨w, .id w, r, hr, c.rules.2.2.1 _ _ _ _ _ ⟨h.1, h.2, rfl⟩⟩)
    else none }

private def monadic := (aliasAdapter.combine component rfl).hooks

private def listModule (rev : Bool) : String :=
  "module M = struct type t 'a = list 'a
  val return : forall 'a. 'a -> list 'a
  let return x = [x]
  val bind : forall " ++ (if rev then "'b 'a" else "'a 'b") ++
    ". list 'a -> ('a -> list 'b) -> list 'b
  let bind xs f = [y | forall (x MEM xs) (y MEM f x) | true]
  end"

private def runDo (lib expr : String) : Check (List Bool) :=
  (linkSourcesWith _ _ monadic
    [("use.lem", "import Library module L = Library.M let out = " ++ expr),
     ("library.lem", lib)]).bind fun d => exportedList d.development "out"

private def block := "do L xs <- [[true;false];[true]]; y <- xs; in [y;y] end"

#guard (runDo (listModule false) block).toOption == some [true, true, false, false, true, true]
#guard (runDo (listModule true) block).toOption == some [true, true, false, false, true, true]
#guard (runDo (listModule true)
  "do L (x,y) <- L.return (true,false); x <- L.return y; in L.return x end").toOption == some [false]
#guard (runDo (listModule false) "do L in [true;false] end").toOption == some [true,false]
#guard !(runDo (listModule false) "do L x <- [true]; in x end").isOk
#guard !(runDo (listModule false) "do L true <- [true]; in [true] end").isOk
#guard !(runDo ((listModule false).replace "type t 'a = list 'a" "") block).isOk
#guard !(runDo ((listModule false).replace "return" "pure") block).isOk
#guard !(runDo ((listModule false).replace "bind" "other") block).isOk

end Silmaril.Logic.Lem.Sugar.Adapter.Tests
