module

import Silmaril.Logic.Lem.Sugar.MaybeBlock.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Sugar.Source.Names
meta import Silmaril.Logic.Lem.Sugar.MaybeBlock.Defs

/-! # Grouped actions and pattern inputs in the composed file linker -/

namespace Silmaril.Logic.Lem.Sugar.Standard.Tests
open Elaboration
open scoped Shallow

private def parsed := lem_files% ["lib.lem" => "
  type maybe 'a = Nothing | Just of 'a
  module L = struct
    type t 'a = list 'a
    val return : forall 'a. 'a -> list 'a
    let return x = [x]
    val bind : forall 'a 'b. list 'a -> ('a -> list 'b) -> list 'b
    let bind xs f = [y | forall (x MEM xs) (y MEM f x) | true]
  end
  val flat : bool * bool * bool let flat = (true,false,true)
  val nested : bool * (bool * bool) let nested = (true,(false,true))
  val tag : bool * bool * bool -> bool
  let tag (x,y,z) = if x then z else y",
  "twice.lem" => "open import Lib
    val twice : (bool * bool * bool) -> list (bool * bool * bool)
    let twice p = do L x <- [p;p]; in L.return x end
    val copy : (bool * bool * bool) -> L.t (bool * bool * bool)
    let copy p = [q | forall (ys MEM [[p;p]]) ((x as q) MEM ys) | true]
    val gather : bool -> (bool * bool * bool) -> list (list (bool * bool * bool) * (bool * bool * bool))
    let gather keep p =
      do L nested <- [x | forall (x MEM (if keep then [p] else [])) | true];
      in [([],nested)] end"]

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
private def linked := parsed.standard t (by rcases ok with rfl | rfl <;> lem_rfl)
private def triple : Core.Ty 0 := .prod .bool (.prod .bool .bool)
private def ref := (Shallow.value? (linked t ok).development ["Twice", "twice"] ⟨0,.arr triple (.list triple)⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

example (x : Bool × Bool × Bool) : (ref t ok).apply Fin.elim0 x = [x,x] := by
  rcases ok with rfl | rfl <;> lem_rfl

private def copy := (Shallow.value? (linked t ok).development ["Twice", "copy"] ⟨0,.arr triple (.list triple)⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

example (x : Bool × Bool × Bool) : (copy t ok).apply Fin.elim0 x = [x,x] := by
  rcases ok with rfl | rfl <;> lem_rfl

-- The action shadows a global pair with a flat triple. Only the
-- signature determines the grouping of the empty list in the result.
private def gather := (Shallow.value? (linked t ok).development ["Twice", "gather"]
  ⟨0, .arr .bool (.arr triple (.list (.prod (.list triple) triple)))⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

example (keep : Bool) (x : Bool × Bool × Bool) :
    (gather t ok).apply Fin.elim0 keep x = if keep then [([], x)] else [] := by
  rcases ok with rfl | rfl <;> cases keep <;> lem_rfl

-- Inspect the installed predicate directly. Its carrier is infinite,
-- but checking the display and observing one argument need no oracle.
private def blanksFile := lem_files% ["blanks.lem" =>
  "let rows = ({[[];[]]} : set (list (list (bool * bool * bool))))"]

private def blanks := blanksFile.standard t (by rcases ok with rfl | rfl <;> lem_rfl)
private def blankRef := (Shallow.value? (blanks t ok).development ["Blanks", "rows"]
  ⟨0, Sets.ty (.list (.list triple))⟩).get (by rcases ok with rfl | rfl <;> lem_rfl)
private def blankRows : List (List (Bool × Bool × Bool)) → Bool :=
  cast (Sets.carrier (blanks t ok).prepared.sets Fin.elim0 (.list (.list triple))) ((blankRef t ok).apply Fin.elim0)

example (xs : List (List (Bool × Bool × Bool))) :
    blankRows t ok xs = (xs == [[], []]) := by
  rcases ok with rfl | rfl <;>
    match xs with
    | [] | (_ :: _) :: _ | [[]] | [] :: (_ :: _) :: _ | [[], []] | [] :: [] :: _ :: _ => lem_rfl

private def lib := String.join ((parsed.val.take 1).map Surface.File.source)

private def checks (t : Surface.Target) (src : String) : Check (List Bool) :=
  (Lem.Standard.linkSources t [("lib.lem", lib)]).bind fun base =>
    (Lem.Standard.linkAfter base [("client.lem", "open import Lib " ++ src)]).map
      fun d => d.development.claims.map Claim.run

private def good := [
  "assert yes : exists (ys IN {if false then [] else [flat]}). exists (y MEM ys). tag y",
  "assert yes : exists (ys IN ({[[];[]]} : set (list (list (bool * bool * bool))))). exists ([] MEM ys). true",
  "let xs = ([[[];[]] | forall (x MEM [nested]) | true] : list (list (list (bool * bool * bool))))
   assert yes : exists (ys MEM xs). exists ([] MEM ys). true",
  "let xs = (do L x <- [nested]; in [[];[]] end : list (list (bool * bool * bool)))
   assert yes : exists ([] MEM xs). true",
  "let xs = ([x | forall (x MEM (if false then [] else [flat])) | true] : list (bool * bool * bool))
   assert yes : exists (x MEM xs). tag x",
  "let xs = ({nested | forall (nested IN {y | forall (y IN {flat}) | true}) | true}
     : set (bool * bool * bool))
   assert yes : exists (x IN xs). tag x",
  "let xs = ([x | forall (x MEM do L y <- [flat]; in if true then [y] else [] end) | true]
     : list (bool * bool * bool))
   assert yes : exists (x MEM xs). tag x",
  "let xs = (do L flat <- do L y <- [nested]; in [y] end;
     in [flat] end : L.t (bool * (bool * bool)))
   assert yes : exists ((_,(_,z)) MEM xs). z",
  "let xs = ([x | forall (x MEM [flat]) | true] : list (bool * bool * bool))
   assert yes : exists (x MEM xs). tag x",
  "let xs = ([(if true then x else flat) | forall (Just x MEM [Nothing;Just flat]) | true]
     : list (bool * bool * bool))
   assert yes : exists (x MEM xs). tag x",
  "let xs = ({x | forall ((x,_) IN {(flat,nested)}) | true} : set (bool * bool * bool))
   assert yes : exists ((p as x) IN xs). tag x",
  "let xs = ([flat | forall (flat MEM [nested]) | true] : list (bool * (bool * bool)))
   assert yes : exists ((_,(_,z)) MEM xs). z",
  "let xs = ({(b,b,b) | b} : set (bool * bool * bool)) assert yes : exists (x IN xs). tag x",
  "let xs = (do L (p as q) <- [flat]; in [x | forall (x MEM [q]) | true] end : L.t (bool * bool * bool))
   assert yes : exists ((v as x) MEM xs). tag x",
  "let xs = (do L x <- ([] : list (bool * bool * bool)); in [x] end : list (bool * bool * bool))
   assert empty : forall (x MEM xs). tag x",
  "assert just : exists (Just x MEM [Nothing; Just flat]). tag x",
  "let xs = (do L x <- [flat]; in [] end : list (bool * bool * bool))
   assert empty : forall (x MEM xs). tag x",
  "assert a : let xs = [flat] in match xs with [] -> false | h :: _ -> tag h end",
  "assert b : exists (x MEM [flat]). tag x",
  "assert c : forall ((x,_) IN {(flat,nested)}). tag x",
  "let bs = [tag x | forall (ys MEM [[flat]]) (x MEM ys) | true] assert d : exists (b MEM bs). b",
  "let bs = do L x <- [flat]; in L.return (tag x) end assert e : exists (b MEM bs). b",
  "let xs = (do L in L.return (true,false,true) end : list (bool * bool * bool))
   assert f : exists (x MEM xs). tag x",
  "let xs = (do L x <- [flat]; in L.return x end : list (bool * bool * bool))
   assert g : exists (x MEM xs). tag x",
  "let xs = (do L x <- [nested]; (x,_) <- [(flat,x)]; in [x] end : list (bool * bool * bool))
   assert h : exists (x MEM xs). tag x",
  "let xs = (do L x <- L.return nested; y <- [x]; in L.return y end : list (bool * (bool * bool)))
   assert i : exists ((_,(_,b)) MEM xs). b"]

private def bad := [
  "let xs = ({if true then [] else [nested]} : set (list (bool * bool * bool)))",
  "assert bad : exists (ys IN ({[[];[nested]]} : set (list (list (bool * bool * bool))))). true",
  "assert bad : let s = {if true then (if true then [nested] else []) else [flat]} in true",
  "assert bad : forall (ys IN {if true then [] else [nested]}). exists (x MEM ys). tag x",
  "let xs = ([[[];[nested]] | forall (x MEM [flat]) | false] : list (list (list (bool * bool * bool))))",
  "let xs = (do L x <- [nested]; in [([],x)] end
     : list (list (bool * bool * bool) * (bool * bool * bool)))",
  "let xs = ({flat | forall (flat IN {y | forall (y IN {nested}) | true}) | true}
     : set (bool * bool * bool))",
  "let xs = ([x | forall (x MEM do L y <- [nested]; in [y] end) | true] : list (bool * bool * bool))",
  "let xs = (do L (p as flat) <- [x | forall (x MEM [nested]) | true];
     in if true then [] else [flat] end : list (bool * bool * bool))",
  "let xs = (do L (x,y,z) <- do L a <- [nested]; in [a] end; in [flat] end : list (bool * bool * bool))",
  "let xs = ([(true,(false,true)) | forall (x MEM [flat]) | true] : list (bool * bool * bool))",
  "let xs = ([(if true then x else nested) | forall (x MEM [flat]) | true] : list (bool * bool * bool))",
  "let xs = [(if false then nested else x) | forall (x MEM [flat]) | true]",
  "let xs = ([x | forall (x MEM (if true then [flat] else [nested])) | true] : list (bool * bool * bool))",
  "let xs = ([flat | forall ((x as flat) MEM [nested]) | true] : list (bool * bool * bool))",
  "let xs = ({x | forall ((x,_) IN {(nested,flat)}) | true} : set (bool * bool * bool))",
  "let xs = ({flat | forall flat | true} : set (bool * bool * bool))",
  "let xs = {nested;flat}",
  "assert bad : exists ((x as flat) IN {nested}). tag flat",
  "let xs = (do L (x as flat) <- [nested]; in [flat] end : list (bool * bool * bool))",
  "let xs = (do L x <- ([] : list (bool * (bool * bool))); in [x] end : list (bool * bool * bool))",
  "assert just : exists (Just x MEM [Just nested]). tag x",
  "assert a : let xs = [nested] in match xs with [] -> false | h :: _ -> tag h end",
  "assert b : exists (x MEM [nested]). tag x",
  "assert c : forall ((x,_) IN {(nested,flat)}). tag x",
  "let bs = [tag x | forall (ys MEM [[nested]]) (x MEM ys) | true]",
  "let bs = do L x <- [nested]; in L.return (tag x) end",
  "let xs = (do L in L.return (true,(false,true)) end : list (bool * bool * bool))",
  "let xs = (do L in L.return (true,false,true) end : list (bool * (bool * bool)))",
  "let xs = (do L x <- [nested]; in L.return x end : list (bool * bool * bool))",
  "let xs = (do L flat <- [nested]; in L.return flat end : list (bool * bool * bool))",
  "let xs = do L (x,y,z) <- [nested]; in [x] end",
  "let xs = do L (x : bool * bool * bool) <- [nested]; in [true] end",
  "assert x : forall ((a,b,c) MEM [nested]). a",
  "assert y : exists (x IN {flat;nested}). true",
  "assert z : let xs = [flat;nested] in true"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  good.all (fun src => (checks t src).toOption == some [true]) &&
  bad.all fun src => match checks t src with
    | .error e => e.span.start.file == "client.lem" && e.message.contains "grouping"
    | .ok _ => false

-- The original refutable block reaches only the covered numeral. The
-- code, annotation and consumer all have to agree, even with a miss symbol.
private def prefix5 := "open import Num Pervasives_extra
  module M = struct
    type t 'a = maybe 'a
    val return : forall 'a. 'a -> maybe 'a
    val bind : forall 'a 'b. maybe 'a -> ('a -> maybe 'b) -> maybe 'b
    let return x = Just x
    let bind x f = match x with Nothing -> Nothing | Just y -> f y end
  end\n"

private def client5 := "
  val triple : maybe (nat * nat * nat) -> list nat
  let triple x = match x with Nothing -> [] | Just (a,b,c) -> [a;b;c] end
  assert found : exists (1::1::1::[] MEM [triple test5]). true"

private def naturalNumerals := "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
    val natFromNumeral : numeral -> nat
    instance (Numeral nat) let fromNumeral n = natFromNumeral n end"

private def sources (src : String) : Sources := [
  ("pervasives_extra.lem", "type maybe 'a = Nothing | Just of 'a"),
  ("num.lem", naturalNumerals),
  ("blocks.lem", prefix5 ++ src ++ client5)]

private def completeFiles (t : Surface.Target) (fs : Sources) : Check (List Bool) :=
  (parseSources fs).bind fun fs =>
    (Lem.Standard.prepare t fs).bind fun p =>
      (linkFilesWith _ _ (cases p HOL.Pointed.point).hooks fs).map fun d => d.claims.map Claim.run

private def fromJust (t : Surface.Target) (operand : String) :=
  completeFiles t [("lib.lem", lib), ("client.lem", "open import Lib
    let xs = (do L Just x <- [Just " ++ operand ++ "]; in [x] end : list (bool * bool * bool))
    assert yes : exists (v MEM xs). tag v")]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (fromJust t "flat").toOption == some [true] &&
  match fromJust t "nested" with
  | .ok _ => false
  | .error e => e.message == "conflicting source tuple grouping"

private def complete (t : Surface.Target) (src : String) := completeFiles t (sources src)

private def fifth := String.join (MaybeBlock.src.val.map Surface.File.source)

private def rejects (t : Surface.Target) (src : String) : Bool :=
  match complete t src with
  | .error e => e.span.start.file == "blocks.lem" && e.message == "conflicting source tuple grouping"
  | .ok _ => false

#guard [Surface.Target.hol, .isabelle].all fun t =>
  match Lem.Standard.linkSources t (sources fifth) with
  | .ok _ => false
  | .error e =>
    e.message == "do pattern requires coverage" &&
    (complete t fifth).toOption == some [true] &&
    (complete t (fifth.replace "M.return (x,y,z)" "(M.return (x,y,z))")).toOption == some [true] &&
    (complete t (fifth.replace "1 <-" "2 <-")).toOption == some [false] &&
    rejects t (fifth.replace "x,y,z" "x,(y,z)") &&
    rejects t (fifth.replace "nat * nat * nat" "nat * (nat * nat)")

-- Ground annotations constrain the actions while the remaining
-- exported slots generalize. The second action sees the new x.
private def inferred := "open import Lib
  let empty = do L x <- [(true:bool)]; y <- []; in y end
  let step f x = do L x <- f (x:bool); y <- f x; in [y] end
  let every xs = forall (xs MEM xs) (x MEM xs). (x:bool)
  let project unused xs = [y | forall ((x,y) MEM xs) | true]"

private def inferChecks (t : Surface.Target) : Check Bool :=
  (Lem.Standard.linkSources t [("lib.lem",lib), ("actions.lem",inferred)]).bind fun d =>
    (Lem.Standard.linkAfter d [("use.lem", "open import Actions
      val left : list bool let left = empty
      val right : list (list bool) let right = empty
      let flip x = if x then [false] else [true]
      assert twice : exists (b MEM step flip true). b
      assert positive : every [[true];[]]
      assert negative : every [[true];[false]]
      assert picked : exists (b MEM project true [([false],true)]). b")]).map fun a =>
      let f : Core.Ty 0 := .arr .bool (.list .bool)
      let has := fun key sig => (d.development.world.lookup ["Actions",key]).any (fun e => decide (e.1 = sig))
      has "empty" ⟨1,.list (.param 0)⟩ && has "step" ⟨0,.arr f f⟩ &&
        has "every" ⟨0,.arr (.list (.list .bool)) .bool⟩ &&
        has "project" ⟨3,.arr (.param 0) (.arr (.list (.prod (.param 1) (.param 2))) (.list (.param 2)))⟩ &&
        a.development.claims.map Claim.run == [true, true, false, true]

-- Offer a bad scheme even when it should never be requested.
private def overrideBinding (t : Surface.Target) (scheme : Core.Scheme) (src : String) : Check Unit :=
  (parseSources [("lib.lem",lib), ("client.lem","open import Lib " ++ src)]).bind fun fs =>
    (Lem.Standard.prepare t fs).bind fun p =>
      let hooks := {p.hooks with propose := fun w hr hd ns e =>
        if Annotation.bindingHead e.val then some scheme else p.hooks.propose w hr hd ns e}
      (linkFilesWith _ _ hooks fs).map fun _ => ()

#guard [Surface.Target.hol,.isabelle].all fun t =>
  let bad := overrideBinding t ⟨1,.bool⟩
  let needsType := "let f x = do L in [(x:bool)] end"
  (inferChecks t).toOption == some true &&
  (bad "let b = do L in [(true:bool)] end").isOk &&
  (bad "let id (x:'a) = do L in [x] end").isOk &&
  !(bad needsType).isOk &&
  !(overrideBinding t ⟨0,.arr (.list .bool) (.list .bool)⟩ needsType).isOk &&
  !(overrideBinding t ⟨0,.arr triple (.list .bool)⟩ needsType).isOk &&
  !(overrideBinding t ⟨0,.arr (.list .bool) .bool⟩
    "let f xs = forall (xs MEM xs) (x MEM xs). (x:bool)").isOk &&
  !(checks t "let f xs = forall (x MEM xs) (flat MEM [nested]). if (x:bool) then true else tag flat").isOk &&
  !(checks t "let f xs = forall (x MEM xs). (x:'a)").isOk &&
  !(checks t "let f xs = [flat | forall (flat MEM [nested]) | tag flat]").isOk &&
  !(checks t "let f x = do L in if true then [(x:bool)] else [[x]] end").isOk &&
  !(checks t "let f x = do L y <- []; in [(x:bool)] end").isOk

private def ground (ty : String) : Option Bool := do
  let [f] ← (parseSources [("action.lem", "let f x = do L in [(x : " ++ ty ++ ")] end")]).toOption | none
  let .value (.plain _ b) := (← f.decls.head?).val | none
  let (_, e) ← bindingRhs b
  return (groundBinding? Numeric.Source.initial 128 e.val).isSome

#guard ground "vector bool (1 + 2)" == some true
#guard ground "vector bool (1 + ''n)" == some false
#guard ground "list 'a" == some false
#guard ground "missing" == some false

-- The field is resolved in its own namespace. The installed resolver
-- fixes the argument of box from the Boolean body, even with no rows.
private def header := "type flag = bool
  type row = <| alive : flag; spare : bool |>
  type box 'a = <| item : 'a; keep : bool |>
  type coords = <| bits : bool * bool * bool; flag : bool |>
  type wrap = Wrap of (bool * bool * bool)
  module Later = struct type flag = list bool end"
private def checkRows (t : Surface.Target) (src : String) : Check (List Bool) :=
  (Lem.Standard.linkSources t [("rows.lem",header), ("lib.lem",lib)]).bind fun d =>
    let prelude := "open import Lib Rows module R = Rows open Rows.Later "
    (Lem.Standard.linkAfter d [("client.lem",prelude ++ src)]).map fun a => a.development.claims.map Claim.run

private def users := "
  let every xs = forall (<| R.item = b |> MEM xs). b
  let keep xs = [x | forall (<| keep = true; item = x |> MEM xs) | true]
  let again xs = do L <| item = x |> <- xs; in [x] end
  let t = <| item = true; keep = false |>
  let f = <| item = false; keep = true |>
  assert all : every [t;t]
  assert missed : every [f;t]
  assert filtered : exists (x MEM keep [t;f]). x
  assert actions : exists (x MEM again [f;t]). x
  assert none : exists (<| R.item = b |> IN {}). b
  assert old : forall (<| alive = b |> IN {}). b
  let projected xs = forall (r MEM xs). r.R.item
  assert yes : projected [t;t]
  assert no : projected [t;f]"

#guard [Surface.Target.hol,.isabelle].all fun t =>
  (checkRows t users).toOption == some [true,false,false,true,false,true,true,false] &&
  !(checkRows t "let k = exists (<| item = x; R.item = y |> IN {}). x").isOk &&
  !(checkRows t "let k = forall (<| alive = x; item = b |> MEM []). b").isOk &&
  !(checkRows t "let k = forall (<| item = _ |> IN {}). true").isOk &&
  !(checkRows t "let k = forall (<| ghost = x |> IN {}). x").isOk &&
  !(checkRows t "let k = forall (<| R.item = b |> MEM [<| alive = true; spare = true |>]). b").isOk &&
  !(checkRows t "let k = forall (<| alive = x |> MEM []). x.R.item").isOk &&
  !(checkRows t "let k = forall (<| item = b |> MEM b). b").isOk &&
  !(checkRows t "let k = exists (<| item = x; keep = x |> MEM []). x").isOk &&
  !(checkRows t "let k xs = forall (<| item = x |> MEM xs). if x then true else [false]").isOk &&
  !(checkRows t "let k = forall (<| item = flat |> MEM [<| item = nested; keep = true |>]). tag flat").isOk

-- Both declared payloads are flat triples. The pattern binds a name
-- also exposed in Lib at a different grouping. Only the new key is usable.
private def groupedRows := "let v = <| bits = flat; flag = false |>
  assert ok : forall (<| flag = x |> IN {}). x
  assert empty : forall (<| bits = (x,y,z) |> IN {}). true
  assert shadow : exists (<| bits = nested |> MEM [v]). tag nested
  let xs = [p | forall (Just <| R.bits = (p as q) |> MEM [Just v; Nothing]) | tag q]
  assert good : exists ((x,y,z) MEM xs). x
  val ys : list (bool * bool * bool)
  let ys = do L <| R.bits = p |> <- [v]; in [p] end
  assert result : exists (p MEM ys). tag p
  let zs = [nested | forall (Wrap nested MEM [Wrap flat]) | true]
  assert ctor : exists (k MEM zs). tag k"

#guard [Surface.Target.hol,.isabelle].all fun t =>
  (checkRows t groupedRows).toOption == some (List.replicate 6 true) &&
  ["let k = forall (<| bits = (x,(y,z)) |> IN {}). true",
   "let k = [true | forall (Just <| bits = (x,(y,z)) |> MEM []) | true]",
   "let k = do L <| bits = (x,(y,z)) |> <- ([] : list coords); in [true] end",
   "assert bad : forall (Wrap (x,(y,z)) MEM [Wrap flat]). true"].all fun src =>
    match checkRows t src with
    | .ok _ => false
    | .error e => e.message == "conflicting tuple grouping on pattern input"

#guard [Surface.Target.hol,.isabelle].all fun t =>
  let row := "let v = <| bits = flat; flag = true |> "
  ["assert bad : forall (<| bits = nested |> MEM [v]). if true then true else
       (exists ((a,(b,c)) MEM [nested]). true)",
   "let bad = [if false then p else nested | forall (<| bits = p |> MEM [v]) | true]",
   "let bad = do L <| bits = p |> <- [v]; in if true then [p] else [nested] end"].all fun src =>
    match checkRows t (row ++ src) with
    | .ok _ => false
    | .error e => e.message == "conflicting tuple grouping on pattern input" ||
                  e.message == "conflicting source tuple grouping"

-- The type parameter of the unsigned empty set is fresh at each
-- import site. A guard constrains the preceding domain even when
-- the yielded pair includes a name shadowing an outer parameter.
private def images (t : Surface.Target) (src : String) : Check (List Bool) :=
  let lib := "let nothing = {}
    let keep b xs = { (b,b) | forall (b MEM xs) | b }"
  (Lem.Standard.linkSources t [("ranges.lem", lib)]).bind fun base =>
    (Lem.Standard.linkAfter base [("client.lem", "open import Ranges " ++ src)]).map
      fun d => d.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (images t "let bs = (nothing : set bool)
    let ps = (nothing : set (bool * bool))
    assert first : forall (x IN bs). x
    assert second : exists (p IN ps). true
    let s = { (match x with true -> true | false -> false end) | forall (x MEM [true]) | true }
    assert delegated : exists (true IN s). true
    assert shadow : exists ((true,true) IN keep false [true;false]). true").toOption ==
    some [true, false, true, true] &&
  !(images t "let bad = (nothing : list bool)").isOk &&
  !(images t "let bad xs = {x | forall (x MEM xs) (x MEM xs) | x}").isOk &&
  !(images t "let bad xs = {x | forall (x MEM xs) (y IN xs) | x}").isOk &&
  !(images t "let bad xs = {x | forall (x MEM xs) | y}").isOk &&
  !(images t "let bad xs = {if x then x else [x] | forall (x MEM xs) | x}").isOk &&
  !(images t "let bad xs = {if x then (x,x,x) else (x,(x,x)) | forall (x MEM xs) | x}").isOk

-- The printer reservation must leave the canonical conjunction's
-- monomorphic type usable for both otherwise ambiguous empty domains.
private def conjunction (t : Surface.Target) (src : String) : Check (List Bool) :=
  let lib := "val (&&) [`and`] : bool -> bool -> bool
    let (&&) x y = if x then y else false
    declare hol target_rep function (&&) = infix right_assoc 0 `/\\`
    declare isabelle target_rep function (&&) = infix right_assoc 0 `\\<and>`"
  (Lem.Standard.linkSources t [("bool.lem", lib), ("exports.lem", "include import Bool")]).bind fun base =>
    (Lem.Standard.linkAfter base [("client.lem", "open import Exports " ++ src)]).map
      fun d => d.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (conjunction t "let test61 = forall ( x IN {} ) ( y MEM [ ] ) . x && y
    assert empty : test61
    assert hit : exists (x IN {true}) (y MEM [false]). x && y").toOption == some [true,false] &&
  !(conjunction t "let bad = forall (x IN {}) (y MEM [[]]). x && y").isOk &&
  !(conjunction t "let bad = exists (x MEM []) (x IN {}). x && x").isOk &&
  !(conjunction t "let bad = forall (x MEM []). if x then x && x else [x]").isOk

private def why (t : Surface.Target) (body : String) :=
  match Lem.Standard.linkSources t [("query.lem", body)] with
  | .error e => some e.message
  | .ok _ => none

-- A rigid slot permits the otherwise unused binder only under a
-- full interpretation. Other unresolved inputs remain errors.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  let free := "missing inferred type for y"
  let signed := "val p : forall 'a. bool let p = exists x y . x"
  why t signed == some "full quantification is unavailable at this type" &&
  why t "let p = exists x y . x" == some "full quantification is unavailable at this type" &&
  why t (signed.replace "x y ." "x y z .") == some free &&
  why t ("let forget z = true " ++ signed.replace ". x" ". if x then forget {y | true} else false") ==
    some free &&
  why t (signed.replace ". x" ". if x then (exists y. y) else false") ==
    some "full quantification is unavailable at this type" &&
  why t (signed.replace "forall 'a." "forall 'a 'b.") == some free &&
  why t (signed.replace "exists x y . x" "exists x y . if x then y else x") == none

section
variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
  (q : (D : Core.TypeModel) → Lem.Standard.Predicates D)

-- A real use of an undetermined type is still ambiguous, even with full predicates.
private def observed := lem_files% ["bad.lem" => "let bad = exists x y . y x"]
private def implicitUse := lem_files% ["query.lem" => "let p = exists x y . x let use = if p then true else false"]
private def ascribed := lem_files% ["query.lem" => "let p = exists x y . x val use : bool let use = p"]
private def mixed := lem_files% ["mixed.lem" => "val f : forall 'a 'b. 'b -> 'b
let f x = x
let copy = f"]
private def ordered := mixed.standard t (by rcases ok with rfl | rfl <;> lem_rfl)

-- Keep both parameters in declaration order, even when the first is phantom.
example : (Shallow.value? (ordered t ok).development ["Mixed","copy"]
    ⟨2, .arr (.param 1) (.param 1)⟩).isSome := by rcases ok with rfl | rfl <;> lem_rfl

include ok in
example : (Lem.Standard.linkFiles t ascribed.val (some q)).isOk = false := by
  rcases ok with rfl | rfl <;> lem_rfl

include ok in
example : (Lem.Standard.linkFiles t observed.val (some q)).isOk = false := by
  rcases ok with rfl | rfl <;> lem_rfl

include ok in
example : (Lem.Standard.linkFiles t implicitUse.val (some q)).isOk = false := by
  rcases ok with rfl | rfl <;> lem_rfl

-- The first name can be the unused one. Two observed Booleans need no parameter.
private def projections := lem_files% ["queries.lem" => "
  let reversed = forall a b . b
  let both = exists x y . if x then y else x"]
private def queries := projections.standardWith t (some q) (by rcases ok with rfl | rfl <;> lem_rfl)

example : (Shallow.value? (queries t ok q).development ["Queries","reversed"] ⟨1, .bool⟩).isSome ∧
    (Shallow.value? (queries t ok q).development ["Queries","both"] ⟨0, .bool⟩).isSome := by
  rcases ok with rfl | rfl <;> constructor <;> lem_rfl
end

-- The operator is resolved through a re-export. The flat head and
-- both lists are inferred. The other head has a signed nested pair.
private def listImports : Sources := [
  ("list.lem", "val (::) : forall 'a. 'a -> list 'a -> list 'a
    declare ascii_rep function (::) = `cons`
    declare hol target_rep function cons = infix `::`
    declare isabelle target_rep function cons = infix `#`"),
  ("num.lem", naturalNumerals),
  ("keys.lem", "include import List Num
    let flat = (true,false,true)
    val nested : bool * (bool * bool)
    let nested = (true,(false,true))
    let fs = flat::[]
    let ns = nested::[]")]

private def consChecks (t : Surface.Target) : Check (List (Option (List Bool))) :=
  (Lem.Standard.linkSources t listImports).map fun lib =>
    let run := fun src =>
      ((Lem.Standard.linkAfter lib [("client.lem", "open import Keys " ++ src)]).map
        fun d => d.development.claims.map Claim.run).toOption
    let shadow := "val (::) : bool * bool * bool -> list (bool * (bool * bool)) -> bool
      let (::) _ _ = true assert ok : "
    [run "let test8 = 1::(2:nat)::[3;4;5;]
       assert good : exists ([1;2;3;4;5] MEM [test8]). true
       val a : list (bool * bool * bool)
       let a = flat::fs
       let b = nested::ns
       let c = []::[fs]
       assert first : exists ((x,y,z) MEM a). x
       assert last : exists ((x,(y,z)) MEM b). z",
     run (shadow ++ "flat::ns"),
     run (shadow ++ "nested::ns"),
     run (shadow ++ "flat::fs"),
     run "let bad = 1::2::[3]",
     run "let bad = 1::(2:nat)::[false]",
     run "let bad = flat::ns",
     run "let bad = nested::fs",
     run "val bad : list (bool * (bool * bool)) let bad = flat::[]",
     run "let bad = if true then flat::[] else nested::[]",
     run "let ignore x = true let bad = ignore ((true,true,true)::[(true,(true,true))])"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (consChecks t).toOption == some ([some [true,true,true], some [true]] ++ List.replicate 9 none)

end Silmaril.Logic.Lem.Sugar.Standard.Tests
