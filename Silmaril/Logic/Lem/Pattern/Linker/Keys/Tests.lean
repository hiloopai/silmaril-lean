module

import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Distinct tuple groups with the same Core carrier -/

namespace Silmaril.Logic.Lem.Pattern.Linker.Keys.Tests
open Elaboration
open scoped Shallow

private def files := lem_files% ["pick.lem" => "
  val pick : (bool * (bool * bool * bool) * (bool * (bool * bool))) -> bool
  let pick p = match p with
    | (true,x,_) -> match x with (_,v,_) -> v end
    | (_,_,x) -> match x with (_,(_,v)) -> v end
  end"]
private def linked := lem_standard% files .hol
private def triple : Core.Ty 0 := .prod .bool (.prod .bool .bool)
private def ref := lem_export% linked.development ["Pick", "pick"]
  ⟨0, .arr (.prod .bool (.prod triple triple)) .bool⟩
private abbrev Triple := Bool × Bool × Bool
private def pick : Bool × Triple × Triple → Bool := lem_at% ref []
example (b : Bool) (x y : Triple) : pick (b, x, y) = if b then x.2.1 else y.2.2 := by
  cases b <;> lem_rfl

public def values : String := "
  type tree 'a = Tip of 'a | Node of tree 'a
  type bundle 'a 'b = Bundle of 'b * 'a
  val flat : bool * bool * bool let flat = (true,false,true)
  val nest : bool * (bool * bool) let nest = (true,(false,true))"

private def run (t : Surface.Target) (src : String) : Check (List Bool) :=
  (Standard.linkSources t [("types.lem", values)]).bind fun lib =>
  (Standard.linkAfter lib [("client.lem", "open import Types " ++ src)]).map
    fun d => d.development.claims.map Claim.run

public def accepted : String := "
  val p : bool * bool * bool
  val q : bool * (bool * bool)
  let (p,q) = (flat,nest)
  assert a : if (match p with (_,x,_) -> x end) then false else true
  assert b : let (_,(_,x)) = q in x
  val get : ((bool * bool * bool) * bool) -> bool -> bool
  let get (x,_) b = match x with (_,_,last) -> if b then last else false end
  assert c : get (p,false) true
  assert d : let x = flat in match nest with x -> match x with (_,(_,v)) -> v end end
  assert e : match nest with ((_,_) as x) -> match x with (_,(_,v)) -> v end end
  assert f : match [p] with [] -> false | h :: _ -> match h with (_,_,v) -> v end end
  assert g : match [q] with [h] -> match h with (_,(_,v)) -> v end | _ -> false end
  val leaf : tree (bool * bool * bool) -> bool
  let leaf t = match t with
    | Tip (_,_,x) -> x
    | Node (Tip y) -> match y with (_,_,x) -> x end
    | Node (Node _) -> false
  end
  val bf : bool * bool * bool
  val bn : bool * (bool * bool)
  let (Bundle bf bn) = Bundle flat nest
  assert h : leaf (Tip bf)
  assert i : leaf (Node (Tip bf))
  assert j : match bn with (_,(_,x)) -> x end"

public def conflicts : List String := [
  "let (_,_,_) = nest",
  "val f : tree (bool * bool * bool) -> bool let f t = match t with Tip (_,(_,x)) -> x | _ -> true end",
  "val f : tree (bool * (bool * bool)) -> bool
    let f t = match t with _ -> true | Node (Tip y) -> match y with (_,_,x) -> x end end",
  "val p : bool * bool * bool let (Bundle _ p) = Bundle flat nest",
  "val p : bool * bool * bool let (p,_) = (nest,true)",
  "val q : bool * (bool * bool) let (_,q) = (true,flat)",
  "assert a : let (p,b) = (nest,true) in match p with (x,y,z) -> b end",
  "assert a : match flat with _ -> true | (_,(_,x)) -> x end",
  "assert a : match nest with (x : bool * bool * bool) -> true end",
  "assert a : match [nest] with [] -> true | h :: _ -> match h with (x,_,_) -> x end end",
  "assert a : match [flat] with [x] -> match x with (a,_) -> a end | _ -> true end",
  "assert a : match [flat; nest] with [] -> false | h :: _ -> true end",
  "assert a : match ([flat; nest]) with (xs : list (bool * bool * bool)) -> true end",
  "val f : (bool * bool * bool) -> bool let f x = match x with (p,(q,r)) -> p end"]

public def passes : Bool := [Surface.Target.hol, .isabelle].all fun t =>
  (run t accepted).toOption == some (List.replicate 10 true) &&
  conflicts.all fun bad => (parseSources [("bad.lem", bad)]).isOk && !(run t bad).isOk

#guard passes

end Silmaril.Logic.Lem.Pattern.Linker.Keys.Tests
