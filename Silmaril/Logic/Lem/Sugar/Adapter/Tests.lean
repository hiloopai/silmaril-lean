module

import Silmaril.Logic.Lem.Sugar.Adapter.Composition.Thms
import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
meta import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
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

-- Types flow out of nested queries, names do not. The inner x shadows
-- the outer x only after its domain has been checked.
#guard (results [("nested.lem",
  "assert a : exists x. exists (x MEM [x]). x
   assert b : forall x. exists (y IN {z | if x then z else false}). y
   assert c : exists x. exists (z MEM [y | forall (y MEM [x]) | true]). z")]).toOption ==
    some [true, false, true]

-- The inner use cannot determine the type of an unused outer name.
#guard !(results [("shadow.lem", "assert q : forall x. exists x. x")]).isOk

-- Only uses of the collection in the body determine its element type.
-- The initializer still sees the old x.
#guard (results [("local.lem",
  "assert empty : let s = {} in forall (x IN s). x
   assert shadow : let x = true in let x = [x] in exists (y MEM x). y
   assert nested : exists x. let s = {x} in exists (y IN s). y")]).toOption ==
    some [true, true, true]
#guard !(results [("local.lem", "assert bad : let s = {} in let s = true in s")]).isOk

-- The recursive truth table observes both components at every depth.
#guard (results [("pairs.lem",
  "let triples = {((a,b),c) | forall (a MEM [true;true]) (b IN {false}) (c IN {true}) | true}
   assert hit : exists (((true,false),true) IN triples). true
   assert miss : exists (((false,false),true) IN triples). true
   assert tail : exists (((true,false),false) IN triples). true")]).toOption == some [true, false, false]

-- The predicate and subsequent restrictions constrain subpatterns of an
-- empty domain. An alias can constrain the whole input, including a wildcard.
#guard (results [("u.lem", "let pred (xs:list nat) = true
  let ok (pair:list nat * bool) = true
  assert q : forall ((xs,b) IN {}) (z MEM [b]). if z then pred xs else false
  assert r : exists (((xs,_) as k) MEM [([],true)]). ok k
  assert s : exists (x::xs MEM []). x
  assert t : forall ([x] IN {[]}). x
  let pairs = {b | forall ((xs,b) MEM [([],true)]) | pred xs}
  assert hit : exists (x IN pairs). x")]).toOption == some [true, true, false, true, true]

-- The spelling of a Bool operator alone cannot certify its truth table.
#guard (results [("bool.lem", "let not x = x"),
  ("use.lem", "open import Bool assert a : exists (x MEM [false]). not x")]).toOption == some [false]

private def exportedList {r D inputs} (d : DevelopmentWith r D inputs) (key : String) :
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

private def listModule (rev : Bool) : String :=
  "module M = struct type t 'a = list 'a
  val return : forall 'a. 'a -> list 'a
  let return x = [x]
  val bind : forall " ++ (if rev then "'b 'a" else "'a 'b") ++
    ". list 'a -> ('a -> list 'b) -> list 'b
  let bind xs f = [y | forall (x MEM xs) (y MEM f x) | true]
  end"

private def runDo (lib expr : String) (target : Surface.Target := .hol) : Check (List Bool) :=
  let sources := [("use.lem", "import Library module L = Library.M let out = " ++ expr), ("library.lem", lib)]
  (parseSources sources).bind fun files =>
    (Datatype.Adapter.prepareOver target carriers files [Sets.head] (Sets.head :: scalarTypes)).bind fun p =>
      have h : Sets.Realizes p.plan.types :=
        (p.agrees Sets.head (by simp)).trans (Sets.realizes_bind TypeModel.unit)
      let datatypes := p.plan.withPatterns target
      let hooks := (datatypes.combine (standard target h) rfl).hooks
      (linkFilesWith _ _ hooks files).bind fun d => exportedList d "out"

private def block := "do L xs <- [[true;false];[true]]; y <- xs; in [y;y] end"

#guard (runDo (listModule false) block).toOption == some [true, true, false, false, true, true]
#guard (runDo (listModule true) block).toOption == some [true, true, false, false, true, true]
#guard (runDo (listModule true)
  "do L (x,y) <- L.return (true,false); x <- L.return y; in L.return x end").toOption == some [false]
#guard (runDo (listModule false) "do L in [true;false] end").toOption == some [true,false]

-- The alias is frozen before M declares its own unrelated type named seq.
private def chained :=
  "type seq 'a = list 'a
   module M = struct
     type t 'x = seq 'x
     type seq 'a = bool * 'a
     val return : forall 'a. 'a -> t 'a
     let return x = [x]
     val bind : forall 'b 'a. t 'a -> ('a -> t 'b) -> t 'b
     let bind xs f = [y | forall (x MEM xs) (y MEM f x) | true]
   end"

#guard (runDo chained block .hol).toOption == some [true,true,false,false,true,true]
#guard (runDo chained block .isabelle).toOption == some [true,true,false,false,true,true]

-- The continuation determines the type of the empty action. The two x
-- bindings have different types and the second RHS still sees the first x.
#guard (runDo chained "do L x <- []; in [if x then true else false] end").toOption == some []
#guard (runDo chained
  "do L x <- []; x <- [if x then [true] else [false]]; y <- x; in [y] end").toOption == some []
#guard (runDo chained
  "do L x <- [true]; x <- [if x then [false] else [true]]; y <- x; in [y] end").toOption == some [false]

-- The second x shadows the first only after its action. The wildcard
-- introduces no name and the missing element type is determined by y.
#guard (runDo chained "do L (x,y) <- [(true,[])]; _ <- [false];
    x <- [if x then y else [false]]; in x end").toOption == some []
#guard (runDo chained "do L (x,y) <- [(false,[])]; _ <- [true];
    x <- [if x then y else [false]]; in x end").toOption == some [false]
#guard (runDo chained "do L ((x,_) as k) <- [];
    y <- L.return (k : bool * bool); in [x] end").toOption == some []
#guard (runDo chained "do L (xs,b) <- [([],false)];
    in if b then (xs : list bool) else [true] end").toOption == some [true]

-- An unusual module can have the required schemes without satisfying
-- monad laws. Its actual bind is called and no return is inserted.
private def discard :=
  (chained.replace "let return x = [x]" "let return x = [x;x]").replace
    "[y | forall (x MEM xs) (y MEM f x) | true]" "[]"

#guard (runDo discard block).toOption == some []
#guard (runDo discard "do L in [true] end").toOption == some [true]

private def optional :=
  "type maybe 'a = Nothing | Just of 'a
   module M = struct
     type t 'a = maybe 'a
     val return : forall 'a. 'a -> maybe 'a
     val bind : forall 'a 'b. maybe 'a -> ('a -> maybe 'b) -> maybe 'b
     let return x = Just x
     let bind x f = match x with Nothing -> Nothing | Just y -> f y end
   end
   val extract : maybe bool -> list bool
   let extract x = match x with Nothing -> [] | Just y -> [y] end"

-- Like the upstream Maybe examples, y itself has a monadic type. The
-- result type fixes both type arguments of the nested Nothing action.
#guard (runDo optional "Library.extract (do L x <- L.return true; y <- Library.Nothing; in y end)"
  .hol).toOption == some []
#guard (runDo optional "Library.extract (do L x <- L.return false; y <- L.return (L.return x); in y end)"
  .isabelle).toOption == some [false]

private def rejectsDo (lib expr reason : String) : Bool :=
  match runDo lib expr with
  | .error d => d.span.start.file == "use.lem" && d.message.contains reason
  | .ok _ => false

#guard rejectsDo (listModule false) "do L x <- [true]; in x end" "monadic type"
#guard rejectsDo (listModule false) "do L true <- [true]; in [true] end" "coverage"
#guard rejectsDo chained "do L (x,x) <- [(true,false)]; in [x] end" "duplicate"
#guard rejectsDo chained "do L x <- [y]; y <- [true]; in [x] end" "unbound"
#guard rejectsDo ((listModule false).replace "type t 'a = list 'a" "") block "unary t"
#guard rejectsDo ((listModule false).replace "type t 'a" "type t 'a 'b") block "unary t"
#guard rejectsDo ((listModule false).replace "type t 'a = list 'a" "type t 'a = bool * 'a") block "unary t"
#guard rejectsDo ((listModule false).replace "return" "pure") block "unary t"
#guard rejectsDo ((listModule false).replace "bind" "other") block "unary t"
#guard rejectsDo ((listModule false).replace "type t 'a = list 'a" "type t ''n = list bool") block "unary t"

-- Even an empty block requires both complete polymorphic schemes.
#guard rejectsDo ((listModule false).replace "forall 'a. 'a -> list 'a" "bool -> list bool")
  "do L in [true] end" "unary t"
#guard rejectsDo ((listModule false).replace "forall 'a 'b. list 'a -> ('a -> list 'b) -> list 'b"
  "forall 'a. list 'a -> ('a -> list 'a) -> list 'a") "do L in [true] end" "unary t"

end Silmaril.Logic.Lem.Sugar.Adapter.Tests
