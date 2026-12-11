module

import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Defs
import all Silmaril.Logic.Lem.Datatype.Source.Types.Check
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
import Silmaril.Logic.Lem.Pattern.Linker.Keys.Results.Thms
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

-- The unsigned test_as3 in tests/backends/pats-demo.lem at the Lem pin.
private def aliases := lem_files% ["alias.lem" => "let test_as3 z =\x20
  match z with
    ((((x1, x2) as x12), ((x3, x4) as x34)) as x1234) -> (x1234, x3, x12)
  end"]
private def lib := lem_standard% aliases .hol
private def left : Core.Ty 4 := .prod (.param 0) (.param 1)
private def input : Core.Ty 4 := .prod left (.prod (.param 2) (.param 3))
private def fn := lem_export% lib.development ["Alias", "test_as3"]
  ⟨4, .arr input (.prod input (.prod (.param 2) left))⟩

private abbrev Pairs (A B C D : HOL.Pointed) :=
  (A.carrier × B.carrier) × (C.carrier × D.carrier)

private def as3 (A B C D : HOL.Pointed) :
    Pairs A B C D → Pairs A B C D × C.carrier × (A.carrier × B.carrier) := lem_at% fn [A, B, C, D]

private theorem as3_eq (A B C D : HOL.Pointed) (z : Pairs A B C D) :
    as3 A B C D z = (z, z.2.1, z.1) := by lem_rfl

private def original {file text} (_ : Shallow.Parsed [(file, text)]) := text

public def library : String := "
  class (Tag 'a) val tag : 'a -> bool end
  instance forall 'a 'b. (Tag ('a * 'b)) let tag x = false end
  instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag x = true end
  val flat : bool * bool * bool let flat = (true,false,true)
  val nest : bool * (bool * bool) let nest = (true,(false,true))
  type box 'a = Wrap of 'a
  type side 'a = Zero | Put of 'a"

public def observations : List String := [
  original aliases ++ "
   assert aliases : match test_as3 ((false,true),(true,false)) with
     (((_,b),_),c,(_,d)) -> if b then if c then d else false else false end",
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
  "let conflict z = match z with
     (((_,_),(_,_)) as q) -> flat | _ -> nest end",
  "val conflict : (bool * bool * bool) -> bool * bool * bool
   let conflict z = match z with (a,(b,c)) -> (a,b,c) end",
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

public def vectors : List String := [
  "val first : bool * bool * bool
   let first = match [|flat|] with [|a|] -> a end
   assert via : tag first",
  "val seg : bool * (bool * bool)
   let seg = match [|nest;nest|] with [|[|a|] [|b|]|] -> b end
   assert parts : if tag seg then false else true",
  "val tail : bool * bool * bool
   let tail = match [|flat;flat|] with [|[|a|] xs|] -> xs.[0] end
   assert rem : tag tail",
  "val at : bool -> bool * bool * bool
   let at b = match b with true -> [|flat|].[0] | false -> flat end
   assert pos : tag (at true)",
  "val v : vector (bool * bool * bool) 1
   let v = match true with true -> [|flat|] | false -> [|flat|] end
   assert vec : match v with [|a|] -> tag a end"]

public def vectorConflicts : List String := [
  "let v = function true -> [|flat|] | false -> [|nest|] end",
  "let v = match [|nest|] with [|a|] -> match a with (x,_,_) -> x end end",
  "let v = match [|flat;flat|] with [|[|a|] [|(_,(_,z))|]|] -> z end",
  "let v = match [|flat;flat|] with [|[|a|] xs|] -> match xs with [|(x,(y,z))|] -> x end end",
  "val v : bool * (bool * bool) let v = match [|flat|] with [|a|] -> a end"]

public def client (text : String) : String := "open import Defs\n" ++ text

public def accepted := client (String.intercalate "\n" observations)

public def vectorClient := client (String.intercalate "\n" vectors)

private def check (t : Surface.Target) : Check Bool :=
  (Standard.linkSources t [("defs.lem", library)]).bind fun imports =>
  (Standard.linkAfter imports [("use.lem", accepted)]).bind fun dev =>
  (Standard.linkAfter imports [("vectors.lem", vectorClient)]).map fun vs =>
  let rejects := (conflicts ++ vectorConflicts).all fun bad =>
    let files := [("bad.lem", client bad)]
    (parseSources files).isOk && match Standard.linkAfter imports files with
      | .error e => e.message.contains "grouping" || e.message.contains "tuple arity"
      | .ok _ => false
  dev.development.claims.map Claim.run == List.replicate observations.length true &&
    vs.development.claims.map Claim.run == List.replicate vectors.length true && rejects

public def passes : Bool := [Surface.Target.hol, .isabelle].all fun t => (check t).toOption == some true

#guard passes

-- Set_extra.chooseAndSplit destructures a call with implicit dictionaries.
private def splitLibrary := "
type maybe 'a = Nothing | Just of 'a
class (C 'a) val keep : 'a -> 'a end
instance (C bool) let keep x = x end
val split : forall 'a. C 'a => 'a -> 'a * 'a
let split x = (x,x)"

private def splitClient := "open import Defs
val triple : forall 'a. C 'a => 'a -> maybe ('a * 'a * 'a)
let triple s = let (x,y) = Defs.split s in Just (x,y,x)
assert yes : match triple true with Nothing -> false | Just (a,b,c) -> a end"

private def splitChecks (t : Surface.Target) : Check Bool :=
  (Standard.linkSources t [("defs.lem", splitLibrary)]).bind fun lib =>
  (Standard.linkAfter lib [("client.lem", splitClient)]).map fun good =>
    let bad := splitClient.replace "Just (x,y,x)" "Just (x,(y,x))"
    good.development.claims.map Claim.run == [true] && match Standard.linkAfter lib [("client.lem", bad)] with
      | .ok _ => false
      | .error d => d.message == "conflicting source tuple grouping"

#guard (splitChecks .hol).toOption == some true
#guard (splitChecks .isabelle).toOption == some true

namespace Imports

-- Both of these imported programs used to pass. Only the explicit
-- nested pattern can consume the producer's pair.
private def original := lem_files% [
  "producer.lem" => "let p = (true,(false,true))",
  "client.lem" => "import Producer let first = match Producer.p with (x,(_,z)) -> x end"]
private def checked := lem_standard% original .hol
private def first := lem_export% checked.development ["Client","first"] ⟨0, .bool⟩

private theorem first_eq : (lem_at% first []) = true := by lem_rfl

private def pairKey : Shape.Binding := ⟨⟨0, triple⟩, ⟨triple, rfl, rfl⟩⟩

private theorem saved :
    checked.development.world.inferred.lookup ["Producer","p"] = some pairKey := by lem_rfl

private def name? : Job → Option Key
  | .definition k _ none _ => some k
  | _ => none

private theorem declared :
    ∃ ns rhs, Shape.InferredOrigin checked.development.world ["Producer","p"] ns rhs pairKey := by
  have job : checked.development.files.jobs.head?.bind name? = some ["Producer","p"] := by lem_rfl
  obtain ⟨j, hj, hn⟩ := Option.bind_eq_some_iff.mp job
  unfold name? at hn
  split at hn
  · cases hn
    exact ⟨_, _, checked.development.inferred_origin (World.start_inferredBound _ _) (List.mem_of_head? hj) saved⟩
  · cases hn

private def mismatch := lem_files% [
  "producer.lem" => "let p = (true,(false,true))",
  "client.lem" => "import Producer let first = match Producer.p with (x,_,z) -> x end"]

private theorem mismatch_rejected :
    diagnostic mismatch.val = some "conflicting tuple grouping on pattern input" := by lem_rfl

public def producer := "module N = struct
  let flat = (true,false,true)
  let nest = (true,(false,true))
  let turn = function (x,y,z) -> (z,x,y) end
  let nested = function (x,(y,z)) -> (z,(x,y)) end
  let both (p: bool * bool * bool) = match p with (x,y,z) -> (x,(y,z)) end
  let triple x = (x,x,x)
  let pairOnly (x,y) = true
  let skip (x,y,z) = true
  let skip2 (x,(y,z)) = true
  let same x y = if true then x else y
  let yes x y = true
  let bothWays f x y = if f x y then true else f y x
end"

public def bridge := "open import Start
module M = Start.N
include M
let relay = turn
let choose = match true with true -> flat | false -> flat end
let mixed = (nest,flat)
let (left,right) = mixed"

/-- The paired programs differ in grouping, never in the erased carrier. -/
public def probes : List (String × String) := [
  ("pairOnly (true,(false,true))",
   "pairOnly (true,false,true)"),
  ("skip (flat,nest,true)",
   "skip (flat,(nest,true))"),
  ("skip2 (flat,(nest,true))",
   "skip2 (flat,nest,true)"),
  ("bothWays yes flat flat",
   "bothWays yes flat nest"),
  ("match same flat flat with (x,_,_) -> x end",
   "match same flat nest with (x,_,_) -> x end"),
  ("let flat = nest in match flat with (a,_) -> a end",
   "let flat = nest in match flat with (a,_,_) -> a end"),
  ("match flat with (x,_,_) -> x end",
   "match flat with (x,(_,_)) -> x end"),
  ("match nest with (x,_) -> x end",
   "match nest with (x,_,_) -> x end"),
  ("match turn flat with (x,_,_) -> x end",
   "match turn nest with (x,_,_) -> x end"),
  ("match nested nest with (x,_) -> x end",
   "match nested flat with (x,_) -> x end"),
  ("match both flat with (x,_) -> x end",
   "match both nest with (x,_) -> x end"),
  ("match triple true with (_,x,_) -> x end",
   "match triple true with (_,(x,_)) -> x end"),
  ("match choose with (x,_,_) -> x end",
   "match choose with (x,_) -> x end"),
  ("match relay (true,false,true) with (x,_,_) -> x end",
   "match relay (true,(false,true)) with (x,_,_) -> x end"),
  ("match left with (x,(_,z)) -> z end",
   "match left with (_,_,z) -> z end"),
  ("match right with (_,_,z) -> z end",
   "match right with (_,(_,z)) -> z end")]

public def client (xs : List String) := "open import Bridge\n" ++
  String.intercalate "\n" (xs.zipIdx.map fun (e, i) => s!"assert p{i} : {e}")

public def accepted := client (probes.map Prod.fst)

private def compare (producer bridge : String) (probes : List (String × String)) (t : Surface.Target) :
    Check Bool :=
  let accepted := client (probes.map Prod.fst)
  (Standard.linkSources t [("start.lem", producer), ("bridge.lem", bridge)]).bind fun imports =>
  (Standard.linkAfter imports [("use.lem", accepted)]).map fun out =>
    out.development.claims.map Claim.run == List.replicate probes.length true &&
    probes.all fun (_, bad) =>
      let files := [("bad.lem", client [bad])]
      (parseSources files).isOk && match Standard.linkAfter imports files with
        | .error e => e.message.contains "grouping"
        | .ok _ => false

public def passes := [Surface.Target.hol, .isabelle].all fun t =>
  (compare producer bridge probes t).toOption == some true

#guard passes

-- The plain signatures used by the class adapter must preserve
-- ordinary inferred keys. The two factories compute different Booleans.
private def instances (t : Surface.Target) : Check (List Bool) :=
  let src := library.replace "val flat : bool * bool * bool " ""
  let src := src.replace "val nest : bool * (bool * bool) " ""
  (Standard.linkSources t [("defs.lem", src)]).bind fun base =>
  (Standard.linkAfter base [("use.lem", "open import Defs
    assert a : tag Defs.flat
    assert b : tag nest
    assert c : let flat = nest in tag flat")]).map fun d =>
    d.development.claims.map Claim.run

#guard (instances .hol).toOption == some [true,false,false]
#guard (instances .isabelle).toOption == some [true,false,false]

end Imports

namespace Lexical

-- A projected function consumes the outer bare parameter in each
-- arm. The two domain aliases have identical Core representations.
public def producer := "
  type flat = bool * bool * bool
  type nest = bool * (bool * bool)
  type fault = One of (bool * (flat -> bool)) | Two of (bool * (flat -> bool))
  val readF : flat -> bool let readF (_,b,_) = b
  val readN : nest -> bool let readN (_,(b,_)) = b
  val later : bool -> flat -> bool let later b x = if b then readF x else false"

private def choose := "
  let pick f X =
    let go y =
      match y with
        One (_name,setgen) -> setgen X
      | Two (_name,setgen) -> setgen X end in
    go f"

public def pick := "open import Start" ++ choose

public def bridge := "open import Start
  module M = Start
  include M
  let plain x = M.readF x
  let nested x = readN x
  let second x = later true x
  let shadow x = if readF x then true else let x = (true,(true,true)) in readN x
  let rebind x = let readN = M.readF in readN x" ++ choose

public def probes : List (String × String) := [
  ("pick (One (true,readF)) (false,true,false)", "pick (One (true,readF)) (false,(true,false))"),
  ("pick (Two (false,readF)) (false,true,false)", "pick (Two (false,readF)) (false,(true,false))"),
  ("plain (false,true,false)", "plain (false,(true,false))"),
  ("nested (false,(true,false))", "nested (false,true,false)"),
  ("second (false,true,false)", "second (false,(true,false))"),
  ("shadow (false,false,false)", "shadow (false,(false,false))"),
  ("rebind (false,true,false)", "rebind (false,(true,false))")]

public def conflicting := ["let unused x = if readF x then true else readN x",
  "let unused x = let y = readN x in readF x"]

public def passes := [Surface.Target.hol, .isabelle].all fun t =>
  (Imports.compare producer bridge probes t).toOption == some true &&
  conflicting.all fun body =>
    match Standard.linkSources t [("start.lem", producer), ("bad.lem", "open import Start " ++ body)] with
    | .ok _ => false
    | .error e => e.span.start.file == "bad.lem" && e.message.contains "grouping"

#guard passes

private def fault : Core.Ty 0 := .named ⟨["Start"], "fault", 0, 0⟩ Fin.elim0 Fin.elim0
private def sig : Core.Scheme := ⟨0, .arr fault (.arr triple .bool)⟩

-- Standard supplies the lowered monotype. Inspect the independently derived export.
private def proposed (t : Surface.Target) (lib src : String) : Check (Option (Core.Ty 0)) :=
  (Standard.linkSources t [("start.lem", lib), ("use.lem", src)]).map fun d => do
    let v ← d.development.world.inferred.lookup ["Use","pick"]
    return (← v.at? sig).val

public def mixed := producer.replace "Two of (bool * (flat" "Two of (bool * (nest"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let wanted := some (some (.arr fault (.arr (TupleShape.tuple [.bool,.bool,.bool]) .bool)))
  let shadow := pick.replace "setgen X end" "let X = (false,(true,false)) in setgen X end"
  (proposed t producer pick).toOption == wanted &&
  (proposed t mixed shadow).toOption == wanted &&
  match proposed t mixed pick with
  | .ok _ => false
  | .error e => e.message.contains "grouping"

private def source := lem_files% [
  "start.lem" => "val readF : (bool * bool * bool) -> bool let readF (_,b,_) = b",
  "use.lem" => "import Start let pick x = Start.readF x"]
private def checked := lem_standard% source .hol
private def original : Core.Scheme := ⟨0, .arr triple .bool⟩
private def symbol := lem_export% checked.development ["Use","pick"] original

private theorem saved :
    ((checked.development.world.inferred.lookup ["Use","pick"]).bind (·.at? original)).map Subtype.val =
      some (.arr (TupleShape.tuple [.bool,.bool,.bool]) .bool) := by decide +kernel

private theorem selects_middle (x y z : Bool) :
    symbol.apply Fin.elim0 (x,y,z) = y := by lem_rfl

private def incompatible := lem_files% ["use.lem" => "
  val f : (bool * bool * bool) -> bool let f (_,b,_) = b
  val g : (bool * (bool * bool)) -> bool let g (_,(b,_)) = b
  let unused x = if f x then true else g x"]

private theorem rejects_conflict :
    diagnostic incompatible.val = some "unknown source tuple grouping" := by lem_rfl

end Lexical

namespace Members

public def producer := "
  type fixed = <| pos : bool * bool * bool |>
  type alike 'a = <| one : 'a; two : 'a |>
  type cell 'a = <| value : 'a |>
  type box = Box of (bool * bool * bool)
  type wrap = Wrap of box
  type tag 'a = Tag of (bool * 'a)
  let fixed = <| pos = (false,true,false) |>
  val make : forall 'a. 'a -> cell 'a
  let make x = <| value = x |>
  let flat = (false,true,false)
  let nest = (false,(true,false))
  let item = Box flat
  let outer = Wrap item
  let tagged = Tag nest
  module R = struct
    type pair = <| pos : bool * (bool * bool) |>
  end
  type duo 'a = bool * 'a
  type abbr = <| point : duo (bool * bool) |>
  let byAlias = <| point = (false,(true,false)) |>
  let other = <| R.pos = (false,(true,false)) |>
  type holder = <| inside : fixed |>
  type bundle 'a = <| item : 'a; flag : bool |>
  type view 'a = cell 'a
  type callback = <| run : (bool * bool * bool) -> bool |>
  type higher = <| save : cell (bool * bool * bool) |>
  type op = Op of ((bool * bool * bool) -> bool)
  let h = <| inside = fixed |>
  let v = <| item = flat; flag = false |>
  val wrapped : view (bool * bool * bool)
  let wrapped = <| value = flat |>
"

public def bridge := "import Start
module M = Start
include M
let part = match fixed with <| M.pos = p |> -> p end
let (Box bound) = item
let forwarded = M.h.M.inside.M.pos
let changed = <| v with flag = true |>
let changed2 = <| v with item = (false,true,true) |>
let cb = <| run = fun x -> match x with (_,t,_) -> t end |>
let boxed = <| run = fun x -> let y = Box x in true |>
let higher = <| save = <| value = flat |> |>
let op = Op (fun x -> match x with (_,t,_) -> t end)"

private def flatMatch (e : String) (pat := "(_,t,_)") := s!"match {e} with {pat} -> t end"

private def projections : List (String × String) :=
  let test := fun e => (flatMatch e, flatMatch e "(_,(t,_))")
  (["fixed.pos", "M.fixed.M.pos", "h.inside.pos", "M.h.M.inside.M.pos", "forwarded",
    "changed.item", "(make flat).value", "wrapped.value", "higher.save.value",
    "(<| fixed with pos = flat |>).pos", "(<| v with item = flat |>).item", "(h.inside).M.pos"].map test) ++
  (["other.M.R.pos", "(<| value = nest |>).value"].map fun e => (test e).swap) ++ [
    ("let fixed = other in " ++ flatMatch "fixed.M.R.pos" "(_,(t,_))",
     "let fixed = other in " ++ flatMatch "fixed.M.R.pos"),
    ("let m = v in " ++ flatMatch "m.item", "let m = v in " ++ flatMatch "m.item" "(_,(t,_))"),
    ("if changed.flag then match changed2.item with (_,_,t) -> t end else false",
     "if changed.flag then match changed2.item with (_,(_,t)) -> t end else false"),
    ("cb.run flat", "cb.run nest")]

public def probes : List (String × String) := projections ++ [
  ("match Box (false,true,false) with Box (_,b,_) -> b end",
   "match Box (false,(true,false)) with Box (_,b,_) -> b end"),
  ("match <| pos = flat |> with <| pos = (_,b,_) |> -> b end",
   "match <| pos = nest |> with <| pos = (_,b,_) |> -> b end"),
  ("match <| fixed with pos = flat |> with <| pos = (_,b,_) |> -> b end",
   "match <| fixed with pos = nest |> with <| pos = (_,b,_) |> -> b end"),
  ("match <| M.value = flat |> with <| M.value = (_,b,_) |> -> b end",
   "match <| M.value = nest |> with <| M.value = (_,b,_) |> -> b end"),
  ("match <| two = flat; one = flat |> with <| two = (_,b,_) |> -> b end",
   "match <| two = flat; one = nest |> with <| two = (_,b,_) |> -> b end"),
  ("let y = nest in match <| R.pos = y |> with <| R.pos = (_,(b,_)) |> -> b end",
   "let y = flat in match <| R.pos = y |> with <| R.pos = (_,(b,_)) |> -> b end"),
  ("match M.other with <| M.R.pos = (_,(b,_)) |> -> b end",
   "match M.other with <| M.R.pos = (_,b,_) |> -> b end"),
  ("match part with (_,b,_) -> b end",
   "match part with (_,(b,_)) -> b end"),
  ("match bound with (_,b,_) -> b end",
   "match bound with (_,(b,_)) -> b end"),
  ("match byAlias with <| point = (_,(b,_)) |> -> b end",
   "match byAlias with <| point = (_,b,_) |> -> b end"),
  ("match fixed with <| pos = (_,b,_) |> -> b end",
   "match fixed with <| pos = (_,(b,_)) |> -> b end"),
  ("match make flat with <| M.value = (_,b,_) |> -> b end",
   "match make flat with <| M.value = (_,(b,_)) |> -> b end"),
  ("match make nest with <| value = (_,(b,_)) |> -> b end",
   "match make nest with <| value = (_,b,_) |> -> b end"),
  ("match item with M.Box (_,b,_) -> b end",
   "match item with M.Box (_,(b,_)) -> b end"),
  ("match outer with Wrap (Box (_,b,_)) -> b end",
   "match outer with Wrap (Box (_,(b,_))) -> b end"),
  ("match tagged with Tag (_,(b,_)) -> b end",
   "match tagged with Tag (_,b,_) -> b end"),
  ("let flat = nest in match fixed with <| M.pos = flat |> -> match flat with (_,b,_) -> b end end",
   "let flat = nest in match fixed with <| M.pos = flat |> -> match flat with (_,(b,_)) -> b end end"),
  ("match item with Box x -> match x with (_,b,_) -> b end end",
   "match item with Box x -> match x with (_,(b,_)) -> b end end")]

/-- No declaration or assertion consumes these values. A later use
cannot be the reason for a type error. -/
public def unused : List String :=
  ["Box (true,(true,false))", "M.Box nest", "Tag flat", "Box other.M.R.pos",
   "<| M.pos = nest |>", "<| R.pos = flat |>", "<| fixed with pos = nest |>",
   "<| M.other with M.R.pos = flat |>", "<| two = flat; one = nest |>", "<| v with item = nest |>",
   "<| v with item = nest; flag = true |>", "(<| value = nest |> : view (bool * bool * bool))",
   "<| save = <| value = nest |> |>", "<| run = fun x -> match x with (_,(t,_)) -> t end |>",
   "Op (fun x -> match x with (_,(t,_)) -> t end)",
   "<| cb with run = fun x -> let y = <| R.pos = x |> in true |>"].map
    fun e => "open import Bridge\nlet unused = " ++ e

private def standalone (t : Surface.Target) : Check Bool :=
  (Standard.linkSources t [("start.lem", producer), ("bridge.lem", bridge)]).map fun imports =>
    unused.all fun text =>
      let files := [("unused.lem", text)]
      (parseSources files).isOk && match Standard.linkAfter imports files with
        | .error e => e.span.start.file == "unused.lem" && e.message.contains "grouping"
        | .ok _ => false

public def passes := [Surface.Target.hol, .isabelle].all fun t =>
  (Imports.compare producer bridge probes t).toOption == some true &&
  (standalone t).toOption == some true

#guard passes

-- The upstream Isabelle emitter rejects this file-level record pattern.
-- Keep it separate from the three-target comparison.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  let lhs := bridge.replace "let part = match fixed with <| M.pos = p |> -> p end" "let <| M.pos = part |> = fixed"
  (Imports.compare producer lhs probes t).toOption == some true

-- Three curried arguments and one flat triple have distinct source
-- arities even when the numeric parameter is phantom.
private def sized (t : Surface.Target) (decl pattern : String) :=
  Standard.linkSources t [("sizes.lem", "type t ''n = " ++ decl ++
    " val f : t 1 -> bool let f x = match x with " ++ pattern ++ " -> b end")]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (sized t "<| pos : bool * bool |>" "<| pos = (b,_) |>").isOk &&
  (sized t "Item of (bool * bool)" "Item (b,_)").isOk &&
  (sized t "<| pos : bool * bool * bool |>" "<| pos = (b,_,_) |>").isOk &&
  (sized t "Item of (bool * bool * bool)" "Item (b,_,_)").isOk &&
  (sized t "Three of bool * bool * bool" "Three b _ _").isOk &&
  [("<| pos : bool * bool * bool |>", "<| pos = (b,(_,_)) |>"),
   ("Item of (bool * bool * bool)", "Item (b,(_,_))")].all fun (d, p) =>
    match sized t d p with
    | .ok _ => false
    | .error e => e.message == "conflicting tuple grouping on pattern input"

private def sources := lem_files% [
  "base.lem" => "type cell = <| pos : bool * bool * bool |>",
  "use.lem" => "import Base
    val get : Base.cell -> bool
    let get x = match x with <| Base.pos = (_,b,_) |> -> b end"]
private def result := lem_standard% sources .hol
private def path : Surface.Path := ⟨⟨default, "Base"⟩, [⟨default, "pos"⟩]⟩
private def cell : Core.TypeCtor := ⟨["Base"], "cell", 0, 0⟩
private def record : Core.Ty 0 := .named cell Fin.elim0 Core.Ty.param
private def flat : Core.Ty 0 := TupleShape.tuple [.bool, .bool, .bool]
private def scheme : Numeric.Ty 0 0 :=
  .arr (.named cell Core.NumExpr.var Numeric.Ty.param) (TupleShape.Symbolic.tuple [.bool,.bool,.bool])
private def pos : TupleShape.Key ((TupleShape.Symbolic.lower scheme).erase Fin.elim0) :=
  TupleShape.Symbolic.Key.erase ⟨scheme, by decide +kernel, rfl⟩ Fin.elim0

private theorem original : pos.val = .arr record flat := by decide +kernel

private theorem declared :
    (publicNames result.development.exports).HasSelector path ⟨⟨0, _⟩, pos⟩ := by
  have h : ((publicNames result.development.exports).fieldBinding path).map Subtype.val =
      some ⟨⟨0, _⟩, pos⟩ := by decide +kernel
  obtain ⟨k, _, eq⟩ := Option.map_eq_some_iff.mp h
  exact eq ▸ k.property

private theorem selected (b : Core.Ty 0) :
    Keys.Selects (publicNames result.development.exports) path record b ↔ b = flat := by
  have h := Keys.Selects.instantiated_iff (c := cell) (sizes := Fin.elim0)
    (τ := Core.Ty.param) (item := flat) (b := b) declared original
  simpa [record, cell, Core.Ty.subst_id] using h

private def conflict := lem_files% ["cell.lem" => "
  type cell = <| pos : bool * bool * bool |>
  val pick : cell -> bool
  let pick x = match x with <| pos = (_,(b,_)) |> -> b end"]

private theorem rejects_field :
    diagnostic conflict.val = some "conflicting tuple grouping on pattern input" := by lem_rfl

-- These formerly passed without any consumer or signature.
private def constructorRhs := lem_files% ["box.lem" =>
  "type box = Box of (bool * bool * bool) let x = Box (true,(true,false))"]

private def recordRhs := lem_files% ["cell.lem" =>
  "type cell = <| pos : bool * bool * bool |> let x = <| pos = (true,(true,false)) |>"]

private theorem rejects_constructor_value :
    diagnostic constructorRhs.val = some "conflicting source tuple grouping" := by lem_rfl

private theorem rejects_record_value :
    diagnostic recordRhs.val = some "unknown or conflicting source grouping for record fields" := by lem_rfl

private def updateRhs := lem_files% ["cell.lem" =>
  "type cell = <| pos : bool * bool * bool |> let edit (c : cell) = <| c with pos = (true,(true,false)) |>"]

private theorem rejects_update_value :
    diagnostic updateRhs.val = some "unknown or conflicting source grouping for record fields" := by lem_rfl

end Members

namespace Indexed

-- The alias reverses the two lengths. Core stores all three outer
-- components as a pair ending in a pair. The middle slot is a pair too.
public def producer := "
  type bitmark ''w = <| flag : bool |>
  type row ''r 'a ''s = bitmark ''s * 'a * bitmark (''r + 1)
  type cell ''m 'a ''n = <| item : row ''n 'a ''m |>
  type pack ''n 'a = Empty | Pack of (row ''n 'a 1)
  val flag1 : bitmark 1
  let flag1 = <| flag = true |>
  val flag3 : bitmark 3
  let flag3 = <| flag = false |>
  val r : cell 1 (bool * bool) 2
  let r = <| item = (flag1,(true,false),flag3) |>
  val flat : cell 1 (bool * bool * bool) 2
  let flat = <| item = (flag1,(false,true,false),flag3) |>
  val nested : cell 1 (bool * (bool * bool)) 2
  let nested = <| item = (flag1,(false,(true,false)),flag3) |>
  val vacant : pack 1 (bool * bool)
  let vacant = Empty"

public def bridge := "import Start
  module A = Start
  include A
  let <| A.item = projected |> = r"

public def probes : List (String × String) := [
  ("match r with <| A.item = (_,(b,_),_) |> -> b end",
   "match r with <| A.item = (_,((b,_),_)) |> -> b end"),
  ("match flat with <| item = (_,(_,b,_),_) |> -> b end",
   "match flat with <| item = (_,(_,(b,_)),_) |> -> b end"),
  ("match nested with <| item = (_,(_,(b,_)),_) |> -> b end",
   "match nested with <| item = (_,(_,b,_),_) |> -> b end"),
  ("match projected with (<| flag = b |>,_,_) -> b end",
   "match projected with (<| flag = b |>,(_,_)) -> b end"),
  ("let <| item = (_,p,_) |> = r in match p with (b,_) -> b end",
   "let <| item = (_,(p,_)) |> = r in match p with (b,_) -> b end"),
  ("match r with <| item = ((a:bitmark 1),(b,_),(c:bitmark 3)) |> -> b end",
   "match r with <| item = ((a:bitmark 1),((b,_),(c:bitmark 3))) |> -> b end"),
  ("match vacant with Empty -> true | A.Pack (<| flag = b |>,_,_) -> b end",
   "match vacant with Empty -> true | A.Pack (<| flag = b |>,(_,_)) -> b end"),
  ("match vacant with Empty -> true | A.Pack p -> match p with (_,(b,_),_) -> b end end",
   "match vacant with Empty -> true | A.Pack p -> match p with (_,((b,_),_)) -> b end end")]

public def swapped := Imports.client
  ["match r with <| item = ((x:bitmark 3),(b,_),(z:bitmark 1)) |> -> b end"]

public def passes := [Surface.Target.hol, .isabelle].all fun t =>
  (Imports.compare producer bridge probes t).toOption == some true &&
  match Standard.linkSources t [("start.lem", producer), ("bridge.lem", bridge), ("use.lem", swapped)] with
  | .ok _ => false
  | .error e => e.span.start.file == "use.lem" && e.message == "pattern annotation mismatch"

#guard passes

-- The last field must project across every preceding slot. Keep the
-- standalone pattern test independent of record construction.
private def wide (pat : String) : String :=
  let names := (List.range 32).map fun i => "f" ++ toString i
  let fields := String.intercalate "; " (names.map (· ++ " : bool"))
  let pats := String.intercalate "; " (names.map (· ++ " = _"))
  "type r ''n = <| " ++ fields ++ "; last : bool * bool * bool |>\n" ++
    "val take : r 2 -> bool\nlet take x = match x with <| " ++ pats ++
    "; last = y |> -> match y with " ++ pat ++ " -> b end end"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (Standard.linkSources t [("wide.lem", wide "(_,b,_)")]).isOk &&
  match Standard.linkSources t [("wide.lem", wide "(_,(b,_))")] with
  | .ok _ => false
  | .error e => e.message == "conflicting tuple grouping on pattern input"

-- Resolving a partial record may omit unmentioned declarations, but
-- never skips a written wildcard or forgets the identity behind an alias.
private def pair := lem_files% ["base.lem" => "type t ''n = <| left : bool; right : bool |>"]
private def missing := lem_files% ["use.lem" =>
  "import Base val f : Base.t 2 -> bool
   let f x = match x with <| Base.left = _; Base.other = _ |> -> true end"]
private def duplicate := lem_files% ["use.lem" =>
  "import Base module A = Base val f : A.t 2 -> bool
   let f x = match x with <| A.left = _; Base.left = _ |> -> true end"]
private def nonlinear := lem_files% ["use.lem" =>
  "import Base val f : Base.t 2 -> bool
   let f x = match x with <| Base.right = b; Base.left = b |> -> b end"]

private theorem rejects_missing :
    diagnostic (pair.val ++ missing.val) = some "unknown field for this type" := by lem_rfl

private theorem rejects_alias :
    diagnostic (pair.val ++ duplicate.val) = some "duplicate record field" := by lem_rfl

private theorem rejects_nonlinear :
    diagnostic (pair.val ++ nonlinear.val) = some "duplicate pattern binding" := by lem_rfl

-- One imported schema determines the entire family of grouped
-- projections, including lengths never mentioned by a consumer.
private def files := lem_files% [
  "base.lem" => "type t ''n 'a = <| data : bool * 'a * bool |>
    type u 'a ''k = Make of (bool * 'a * bool)",
  "use.lem" => "import Base module A = Base include A"]
private def result := lem_standard% files .hol
private def imports := publicNames result.development.exports
private def host := (imports.modules.lookup "Use").getD (.mk [] [] [])
private def path : Surface.Path := ⟨⟨default, "Use"⟩, [⟨default, "data"⟩]⟩
private def head : Core.TypeCtor := ⟨["Base"], "t", 1, 1⟩
private def item : Numeric.Ty 1 1 := TupleShape.Symbolic.tuple
  [.bool, .param 0, .bool]
private def field : Shape.IndexedMember := Datatype.Adapter.Member.freeze head
  (.arr (.named head Core.NumExpr.var Numeric.Ty.param) item) (by decide +kernel)

private theorem carried : host.symbols.indexedFields.lookup ["Base","data"] = some field := by decide +kernel

private theorem grouped {n} (ν : Numeric.Assignment 1) (τ : Fin 1 → Core.Ty n) (b : Core.Ty n) :
    Keys.Selects imports path (.named head ν τ) b ↔
      (∀ i, TupleShape.Valid (τ i)) ∧ b = (item.erase ν).subst τ :=
  Keys.Selects.indexed_iff (x := field) (by decide +kernel) (.child (by lem_rfl) (.here host))
    (by decide +kernel) carried rfl ν τ b

private def ctor : Surface.Path := ⟨⟨default, "Use"⟩, [⟨default, "Make"⟩]⟩
private def variant : Core.TypeCtor := ⟨["Base"], "u", 1, 1⟩
private def make : Shape.IndexedMember := Datatype.Adapter.Member.freeze variant
  (.arr item (.named variant Core.NumExpr.var Numeric.Ty.param)) (by decide +kernel)
private def w := result.development.world

private theorem ctorFamily : (w.familyAt ["Base","Make"]).map Numeric.Family.profile =
    some ⟨1, 1, ⟨[], make.body⟩⟩ := by decide +kernel

private theorem ctorKnown {n} (ν : Numeric.Assignment 1) (τ : Fin 1 → Core.Ty n) :
    Keys.ConstructorScheme w imports ctor (.named variant ν τ) (make.specialize ν) := by
  obtain ⟨g, hg, eq⟩ := Option.map_eq_some_iff.mp ctorFamily
  exact .indexed (k := ["Base","Make"]) (b := make) (by decide +kernel) (by lem_rfl)
    (.child (by lem_rfl) (.here host)) (by decide +kernel) hg eq ⟨ν, τ, rfl, rfl⟩

private theorem argument {n} (ν : Numeric.Assignment 1) (τ : Fin 1 → Core.Ty n) (ds : List (Core.Ty n)) :
    Keys.Domains w imports ctor (.named variant ν τ) ds ↔
      (∀ i, TupleShape.Valid (τ i)) ∧ ds = [(item.erase ν).subst τ] :=
  Keys.Domains.indexed_iff (x := make) (items := [item]) rfl ν τ (ctorKnown ν τ) ds

end Indexed

end Silmaril.Logic.Lem.Pattern.Linker.Keys.Results.Tests
