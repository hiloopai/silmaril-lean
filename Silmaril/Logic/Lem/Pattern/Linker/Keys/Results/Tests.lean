module

import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Imported signatures, ordered arms and different instances at the same carrier -/

namespace Silmaril.Logic.Lem.Pattern.Linker.Keys.Results.Tests
open Elaboration
open scoped Shallow

private def files := lem_files% ["turn.lem" => "
  val turn : bool -> (bool * bool * bool) -> bool * bool * bool
  let turn b t = match b with
    | true -> t
    | false -> let (x,y,z) = t in (z,y,x)
  end"]
private def linked := lem_standard% files .hol
private def triple : Core.Ty 0 := .prod .bool (.prod .bool .bool)
private def ref := lem_export% linked.development ["Turn", "turn"] ⟨0, .arr .bool (.arr triple triple)⟩
private abbrev Triple := Bool × Bool × Bool
private def turn : Bool → Triple → Triple := lem_at% ref []

private theorem turn_eq (b x y z : Bool) : turn b (x, y, z) = if b then (x, y, z) else (z, y, x) := by
  cases b <;> lem_rfl

-- Even an unreachable unsigned arm must agree with the first result.
private def inconsistent := lem_files% ["bad.lem" => "
  let v = match true with
    | _ -> (true,false,true)
    | false -> (true,(false,true))
  end"]
private def diagnostic (xs : List Surface.File) : Option String :=
  match Standard.linkFiles .isabelle xs with
  | .ok _ => none
  | .error e => some e.message

private theorem rejected :
    diagnostic inconsistent.val = some "unknown or conflicting pattern result grouping" := by lem_rfl

public def library : String := "
  class (Tag 'a) val tag : 'a -> bool end
  instance forall 'a 'b. (Tag ('a * 'b)) let tag x = false end
  instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag x = true end
  val flat : bool * bool * bool let flat = (true,false,true)
  val nest : bool * (bool * bool) let nest = (true,(false,true))
  type box 'a = Wrap of 'a
  type side 'a = Zero | Put of 'a"

public def observations : List String := [
  "val f : bool -> bool * bool * bool
   let f x = match x with true -> flat | false -> (false,true,false) end
   assert a : tag (f false)",
  "val g : bool -> bool * (bool * bool)
   let g = function true -> nest | false -> (false,(true,false)) end
   assert b : if tag (g true) then false else true",
  "assert c : match (match true with true -> flat | false -> flat end) with (x,_,_) -> x end",
  "assert d : let x = match true with true -> flat | false -> flat end in tag x",
  "val q : bool * (bool * bool)
   let q = let (x,y) = (flat,nest) in match true with true -> y | false -> y end
   assert e : if tag q then false else true",
  "val r : bool * bool * bool
   let r = match nest with _ -> let x = flat in x end
   assert f : tag r",
  "val a : bool * bool * bool
   val b : bool * (bool * bool)
   let (a,b) = match true with true -> (flat,nest) | false -> (flat,nest) end
   assert g : if tag b then false else tag a",
  "val unbox : box (bool * bool * bool) -> bool * bool * bool
   let unbox = function Wrap x -> x end
   assert h : tag (unbox (Wrap flat))",
  "val elements : bool -> list (bool * bool * bool)
   let elements x = match x with true -> [] | false -> [flat] end
   assert i : match elements false with x :: _ -> tag x | [] -> false end",
  "assert j : match (match false with true -> [] | false -> [nest] end)
       with [] -> false | b :: _ -> if tag b then false else true end",
  "val project : (bool * (bool * bool * bool)) -> bool * bool * bool
   let project (x,y) = match x with true -> y | false -> flat end
   assert k : tag (project (true,flat))",
  "val shadow : ((bool * bool * bool) * (bool * (bool * bool))) -> bool * (bool * bool)
   let shadow p = let x = flat in match p with (_,x) -> x end
   assert m : if tag (shadow (flat,nest)) then false else true",
  "val get : side (bool * bool * bool) -> bool * bool * bool
   let get = function Zero -> flat | Put x -> x end
   assert n : tag (get (Put flat))",
  "val home : side (bool * (bool * bool)) -> bool * (bool * bool)
   let home = function Defs.Zero -> nest | Defs.Put x -> x end
   assert o : if tag (home (Put nest)) then false else true",
  "val sw : (bool * bool * bool) -> side bool -> bool * bool * bool
   let sw x s = match s with Zero -> x | Put x -> (x,x,x) end
   assert p : match sw flat (Put true) with (_,x,_) -> x end",
  "val sh : bool * (bool * bool)
   let sh = match flat with (_ as Zero) -> match nest with Zero -> Zero end end
   assert u : if tag sh then false else true",
  "let m = match flat with Put -> Put end
   assert v : match m with (x,_,_) -> x end",
  "let only = function (x : bool * bool * bool) -> x end
   assert w : match only flat with (x,_,_) -> x end",
  "val depack : bool * bool * bool
   let depack = let Wrap x = Wrap flat in x
   assert y : tag depack",
  "val turn : (bool * bool * bool) -> bool * bool * bool
   let turn = fun (x,y,z) -> (z,y,x)
   assert z : match turn (false,false,true) with (x,_,_) -> x end",
  "let flip = function (x,y,z) -> (z,y,x) end
   assert inferred : match flip (false,false,true) with (x,_,_) -> x end",
  "val nested : bool -> bool * bool * bool
   let nested b = match (match b with true -> flat | false -> flat end) with t -> t end
   assert picked : tag (nested false)",
  "val app : bool * bool * bool
   let app = match true with _ ->
     let local (b:bool) : bool * bool * bool = match b with true -> flat | false -> flat end in local true end
   assert localfn : tag app"
]

public def conflicts : List String := [
  "let choose x = match x with true -> flat | false -> nest end",
  "let choose = function true -> flat | false -> nest end",
  "let v = match true with _ -> flat | false -> nest end",
  "let (x,y,z) = match true with true -> flat | false -> nest end",
  "let v = match (match true with true -> flat | false -> flat end) with (x,(y,z)) -> z end",
  "let (x,(y,z)) = match true with true -> flat | false -> flat end",
  "let v = match (let x = nest in x) with (x,y,z) -> z end",
  "val f : bool -> bool * bool * bool let f x = match x with true -> flat | false -> nest end",
  "val f : bool -> bool * (bool * bool) let f = function true -> flat | false -> flat end",
  "val v : bool * (bool * bool) let v = let (x,y) = (flat,nest) in x",
  "let v = let x = flat in match nest with x -> x | _ -> flat end",
  "let v = match true with true -> [flat] | false -> [nest] end",
  "let v = match (flat,nest) with (x,_) -> x | (_,x) -> x end",
  "val a : bool * bool * bool
   let (a,_) = match true with true -> (nest,flat) | false -> (nest,flat) end",
  "val sh : bool * bool * bool
   let sh = match flat with (_ as Zero) -> match nest with Zero -> Zero end end",
  "let over = match nest with Put -> Put | _ -> flat end",
  "val f : (bool * bool * bool) -> bool * (bool * bool) let f = fun (x,y,z) -> (x,y,z)",
  "let f = function (x,y,z) -> (x,y,z) | _ -> nest end",
  "let f = fun (x,y,z) -> match true with true -> flat | false -> nest end",
  "val f : bool -> bool * bool * bool
   let f b = match (match b with true -> nest | false -> nest end) with t -> t end"
]

public def client (text : String) : String := "open import Defs\n" ++ text

public def accepted := client (String.intercalate "\n" observations)

private def check (t : Surface.Target) : Check Bool :=
  (Standard.linkSources t [("defs.lem", library)]).bind fun imports =>
  (Standard.linkAfter imports [("use.lem", accepted)]).map fun dev =>
  let rejects := conflicts.all fun bad =>
    let files := [("bad.lem", client bad)]
    (parseSources files).isOk && match Standard.linkAfter imports files with
      | .error e => e.message.contains "grouping" || e.message.contains "tuple arity"
      | .ok _ => false
  dev.development.claims.map Claim.run == List.replicate observations.length true && rejects

public def passes : Bool := [Surface.Target.hol, .isabelle].all fun t => (check t).toOption == some true

#guard passes

end Silmaril.Logic.Lem.Pattern.Linker.Keys.Results.Tests
