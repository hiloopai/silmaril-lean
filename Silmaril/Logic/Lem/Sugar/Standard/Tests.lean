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
    let copy p = [q | forall (ys MEM [[p;p]]) ((x as q) MEM ys) | true]"]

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

private def lib := String.join ((parsed.val.take 1).map Surface.File.source)

private def checks (t : Surface.Target) (src : String) : Check (List Bool) :=
  (Lem.Standard.linkSources t [("lib.lem", lib)]).bind fun base =>
    (Lem.Standard.linkAfter base [("client.lem", "open import Lib " ++ src)]).map
      fun d => d.development.claims.map Claim.run

private def good := [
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

private def sources (src : String) : Sources := [
  ("pervasives_extra.lem", "type maybe 'a = Nothing | Just of 'a"),
  ("num.lem", "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
    val natFromNumeral : numeral -> nat
    instance (Numeral nat) let fromNumeral n = natFromNumeral n end"),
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

end Silmaril.Logic.Lem.Sugar.Standard.Tests
