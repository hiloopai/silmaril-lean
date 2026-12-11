module

import Silmaril.Logic.Lem.Numeric.Adapter.Nominal.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Indexed constructor payloads at full and partial applications -/

namespace Silmaril.Logic.Lem.Numeric.Adapter.Nominal.GroupedTests
open Elaboration
open scoped Shallow

private def scalar := "type t ''n = Item of bool"
private def flat := "type t ''n = Item of (bool * bool * bool)"
private def nested := "type t ''n = Item of (bool * (bool * bool))"
private def triple := "val q : t 1 let q = Item (true,false,false)"
private def pair := "val q : t 1 let q = Item (true,(false,false))"

private def rows := "type row ''h 'a ''w = vector bool ''w * 'a * vector bool (''h + 1)
type packet ''r 'a ''s = P of bool * (row ''s 'a ''r) * bool"
private def applied := "module Q = Nodes include Q
val q : packet 1 bool 2
let q = Q.P true ([|false|],true,[|true;false;true|]) false"
private def partialCall := "val mk : forall 'a. 'a -> vector bool 3 -> bool -> packet 1 'a 2
let mk x v = P true ([|true|],x,v)
val q : packet 1 bool 2 let q = mk true [|false;true;false|] true"
private def observe := "
val read : packet 1 bool 2 -> bool
let read x = match x with P a (l,b,r) c -> (r : vector bool 3).[2] end
assert hit : read q"

-- No result guide is available in these definitions. Both lengths
-- and the ordinary parameter must come from the actual operands.
private def cells := "type row ''w 'a ''h = vector bool ''w * 'a * vector bool ''h
type box ''m 'a ''n = B of (row ''n 'a ''m)"
private def build := "B ([|true;false|],true,[|true|])"
private def extract := "
val read : box 1 bool 2 -> bool
let read x = match x with B (l,b,r) -> b end
assert hit : read q"
private def shared := "type box ''w 'a = B of (vector bool ''w * 'a * bool) * vector bool ''w"
private def first := "B ([|true;false|],true,false)"

private def use (lib code : String) : Sources :=
  [("nodes.lem", lib), ("client.lem", "open import Nodes\n" ++ code)]

/-- Compare these same two-file clients with the pinned typechecker.
An empty list of observations means the declaration must link. -/
public def cases : List (String × List (String × String) × Option (List Bool)) :=
  [("flat", use flat triple, some []),
   ("nested", use nested pair, some []),
   ("zero", use flat (triple.replace "t 1" "t 0"), some []),
   ("scalarZero", use scalar "val q : t 0 let q = Item true", some []),
   ("scalarOne", use scalar "val q : t 1 let q = Item true", some []),
   ("alias", use flat ("module Q = Nodes " ++ triple.replace "Item" "Q.Item"), some []),
   ("wrongPair", use flat pair, none),
   ("wrongTriple", use nested triple, none),
   ("shadow", use flat "module Q = Nodes let f (Q : bool) : t 1 = Q.Item (true,false,false)", none),
   ("inferred", use rows ((applied.replace "val q : packet 1 bool 2" "") ++ observe), some [true]),
   ("operands", use cells ("let a = [|true;false|] let b = [|true|] let q = B (a,true,b)" ++ extract),
     some [true]),
   ("indexed", use cells ("let q = [|" ++ build ++ ";" ++ build.replace ",true," ",false," ++ "|].[1]" ++ extract),
     some [false]),
   ("inferredBoundary", use cells ("let q = " ++ build.replace ",true,[|true|]" ",(true,[|true|])"), none),
   ("inferredPrefix", use shared ("let mk = " ++ first ++ " let q = mk [|true;false|]"), some []),
   ("sharedWidth", use shared ("let q = " ++ first ++ " [|true|]"), none),
   ("rows", use rows (applied ++ observe), some [true]),
   ("partial", use rows (partialCall ++ observe), some [false]),
   ("width", use rows (applied.replace "1 bool 2" "2 bool 1"), none),
   ("boundary", use rows (applied.replace ",true,[|true;false;true|]" ",(true,[|true;false;true|])"), none),
   ("prefixBoundary", use rows (partialCall.replace ",x,v)" ",(x,v))"), none)]

private def check (t : Surface.Target) (ss : Sources) (expected : Option (List Bool)) : Bool := Id.run do
  let [lib, user] := ss | return false
  let .ok base := Standard.linkSources t [lib] | return false
  for result in [Standard.linkSources t [lib, user], Standard.linkAfter base [user]] do
    match result with
    | .ok d =>
      unless (d.development.world.lookup ["Client","q"]).isSome &&
        some (d.development.claims.map Claim.run) == expected do return false
    | .error _ => if expected.isSome then return false
  return true

#guard [Surface.Target.hol, .isabelle].all fun t =>
  cases.all fun (_, ss, expected) => check t ss expected

-- A fresh forwarding function keeps the nominal family and its model.
-- This client supplies the Core type explicitly.
private def imported (t : Surface.Target) : Bool := Id.run do
  let src := "let mk = Item
val read : t 5 -> bool
let read p = match p with Item (_,b,_) -> b end"
  let .ok d := Standard.linkSources t (use flat src) | return false
  let path := fun (x : String) => Surface.Path.mk ⟨default,"Client"⟩ [⟨default,x⟩]
  let out : Core.Ty 0 := .named ⟨["Nodes"], "t", 0, 1⟩ (fun _ => 5) Fin.elim0
  let head := Core.Ty.arr (.prod .bool (.prod .bool .bool)) out
  let .ok mk := d.specialize (path "mk") [5] [] head | return false
  let .ok read := d.development.exported (path "read") (.arr out .bool) | return false
  let w := d.development.world
  let _ := w.types
  let run := fun (b : Bool) => read.term.value w.runtime Fin.elim0 (mk.term.value w.runtime Fin.elim0 (false,b,true))
  return run true && !(run false) && !(d.specialize (path "mk") [4] [] head).isOk

#guard [Surface.Target.hol, .isabelle].all imported

private def files := lem_files% ["sample.lem" =>
  "type t ''n = Item of (bool * bool * bool)
   val q : t 1 let q = Item (true,false,false)"]
private def linked := lem_standard% files .hol

private def stored (w : World) : Option (Key × String × List Nat) := do
  let ⟨s, _⟩ ← w.lookup ["Sample", "q"]
  let .named c ns _ := s.body | none
  return (c.modulePath, c.name, List.ofFn ns)

private theorem installed : stored linked.development.world = some (["Sample"], "t", [1]) := by lem_rfl

private def clash := lem_files% ["sample.lem" =>
  "type t ''n = Item of (bool * bool * bool)
   val q : t 1 let q = Item (true,(false,false))"]

private theorem rejected : (Standard.linkFiles .isabelle clash.val).toOption.isNone = true := by lem_rfl

end Silmaril.Logic.Lem.Numeric.Adapter.Nominal.GroupedTests
