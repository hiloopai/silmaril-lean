module

import Silmaril.Logic.Lem.CrossTarget.Defs
import Silmaril.Logic.Lem.Shallow.Defs
meta import Silmaril.Logic.Lem.CrossTarget.Defs
meta import Silmaril.Logic.Lem.Shallow.Defs

/-! # Imported set and map operations in a typed Lem client -/

namespace Silmaril.Logic.Lem.Library.Collections
open Core Elaboration

-- Declarations from the pinned collection modules and their dependencies
-- (NOTICES/Lem/LICENSE). The bool instance and client are local.
private def classes := ("basic_classes.lem", "
type ordering = LT | EQ | GT
class ( SetType 'a )
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end
instance (SetType bool)
  let setElemCompare x y = if x then (if y then EQ else GT) else (if y then LT else EQ)
end")

private def sets := ("set.lem", "
open import Basic_classes
open import {hol} `lemTheory`
open import {isabelle} `$LIB_DIR/Lem`
val empty : forall 'a. SetType 'a => set 'a
declare hol target_rep function empty = `EMPTY`
declare isabelle target_rep function empty = `{}`
val (IN) [`member`] : forall 'a. SetType 'a => 'a -> set 'a -> bool
let inline {coq} member = memberBy setElemCompare
declare isabelle target_rep function member = infix `\\<in>`
declare hol target_rep function member = infix `IN`
val (union) : forall 'a. SetType 'a => set 'a -> set 'a -> set 'a
declare hol target_rep function (union) = infix `UNION`
declare isabelle target_rep function (union) = infix `\\<union>`
val difference : forall 'a. SetType 'a => set 'a -> set 'a -> set 'a")

private def extra := ("set_extra.lem", "
open import Basic_classes Set
val universal : forall 'a. SetType 'a => set 'a")

private def maps := ("map.lem", "
open import Basic_classes Set Maybe
open import {hol} `finite_mapTheory` `finite_mapLib`
type map 'k 'v
declare isabelle target_rep type map = `Map.map`
declare hol target_rep type map = `fmap`
class ( MapKeyType 'a )
  val {ocaml;coq} mapKeyCompare : 'a -> 'a -> ordering
end
default_instance forall 'a. SetType 'a => ( MapKeyType 'a )
  let mapKeyCompare = setElemCompare
end
val empty : forall 'k 'v. MapKeyType 'k => map 'k 'v
declare hol target_rep function empty = `FEMPTY`
declare isabelle target_rep function empty = `Map.empty`
val lookup : forall 'k 'v. MapKeyType 'k => 'k -> map 'k 'v -> maybe 'v
let inline {coq} lookup = lookupBy mapKeyCompare
declare isabelle target_rep function lookup k m = ``m k
declare hol target_rep function lookup k m = `FLOOKUP` m k
val findWithDefault : forall 'k 'v. MapKeyType 'k => 'k -> 'v -> map 'k 'v -> 'v
let inline findWithDefault k v m = fromMaybe v (lookup k m)
val domain : forall 'k 'v. MapKeyType 'k, SetType 'k => map 'k 'v -> set 'k
declare isabelle target_rep function domain = `Map.dom`
declare hol target_rep function domain = `FDOM`
val (union) : forall 'k 'v. MapKeyType 'k => map 'k 'v -> map 'k 'v -> map 'k 'v
declare isabelle target_rep function (union) = infix `++`
declare hol target_rep function (union) = `FUNION`")

private def maybe := ("maybe.lem", "type maybe 'a = Nothing | Just of 'a
val fromMaybe : forall 'a. 'a -> maybe 'a -> 'a
let fromMaybe d mb = match mb with Just v -> v | Nothing -> d end")

private def failure := ("assert_extra.lem", "val failwith: forall 'a. string -> 'a")

private def find := ("map_extra.lem", "
open import Basic_classes Assert_extra Maybe Set Map
val find : forall 'k 'v. MapKeyType 'k => 'k -> map 'k 'v -> 'v
let find k m = match (lookup k m) with Just x -> x | Nothing -> failwith \"Map_extra.find\" end
declare isabelle target_rep function find = `map_find`
declare hol target_rep function find k m = `FAPPLY` m k
declare compile_message find = \"find is only defined if the key is found. Use lookup instead and handle the not-found case explicitly.\"")

private def relations := ("relation.lem", "
open import Basic_classes Set
open import {hol} `set_relationTheory`
type rel_pred 'a 'b = 'a -> 'b -> bool
type rel_set 'a 'b = set ('a * 'b)
type rel 'a 'b = rel_set 'a 'b
val relToSet : forall 'a 'b. SetType 'a, SetType 'b => rel 'a 'b -> rel_set 'a 'b
val relFromSet : forall 'a 'b. SetType 'a, SetType 'b => rel_set 'a 'b -> rel 'a 'b
let inline relToSet s = s
let inline relFromSet r = r")

private def client := ("client.lem", "
open import Basic_classes Set Set_extra Relation Map Map_extra
val merge : map bool bool -> map bool bool -> map bool bool
let merge x y = x union y
val keep : rel bool bool -> rel bool bool
let keep r = relFromSet (relToSet r)
val get : map bool bool -> bool
let get m = find true m
assert missing : Map.findWithDefault true true Map.empty
assert emptyDomain : Set.member true (domain (Map.empty : map bool bool))
assert universe : Set.member false (difference universal Set.empty)")

private def files : Sources := [client, relations, find, failure, maybe, extra, maps, sets, classes]

private def observe {t ss} (linked : Standard.Linked t ss) : Check (List Bool) := do
  let d := linked.development
  let h : Carriers linked.prepared.types := ⟨linked.prepared.sets, linked.prepared.maps⟩
  let u : Ty 0 := mapTy .bool .bool
  let q : Ty 0 := rel .bool
  let some merge := Shallow.value? d ["Client", "merge"] ⟨0, .arr u (.arr u u)⟩
    | reject default "expected a map union"
  let some get := Shallow.value? d ["Client", "get"] ⟨0, .arr u .bool⟩
    | reject default "expected lookup"
  let some keep := Shallow.value? d ["Client", "keep"] ⟨0, .arr q q⟩
    | reject default "expected a relation"
  let e := h.table Fin.elim0 .bool .bool
  let m := e.symm (fun _ => some true)
  let n := e.symm (fun _ => some false)
  let pred := h.pred Fin.elim0 (.prod .bool .bool)
  let edge := pred (keep.apply Fin.elim0 (pred.symm (fun p => p.1 && !p.2)))
  let v := get.apply Fin.elim0 (merge.apply Fin.elim0 m n)
  return v :: edge (true, false) :: edge (false, true) :: d.claims.map Claim.run

-- Check both selections and their shared source identities before
-- comparing the outcomes of the ordinary client definitions.
#guard (CrossTarget.linkSources files).toOption.any fun d =>
  (observe d.hol).toOption == some [true, true, false, true, false, true] &&
  (observe d.isa).toOption == some [false, true, false, true, false, true]

private def rejects (old new : String) : Bool :=
  !(Standard.linkSources .hol (files.map fun (path, text) => (path, text.replace old new))).isOk

#guard rejects "[`member`]" "[`other`]"
#guard rejects "{ocaml;coq} setElemCompare" "setElemCompare"
#guard rejects "{ocaml;coq} mapKeyCompare" "mapKeyCompare"
#guard rejects "MapKeyType 'k, SetType 'k" "SetType 'k, MapKeyType 'k"
#guard rejects "MapKeyType 'k, SetType 'k" "MapKeyType 'k, SetType 'v"
#guard rejects "val universal" "val choose : forall 'a. SetType 'a => set 'a -> 'a  val universal"
#guard rejects "val universal" "val universal : forall 'a. SetType 'a => set 'a  val universal"
#guard rejects "`FUNION`" "`UNION`"
#guard rejects "`fmap`" "`Map.map`"
#guard rejects "`FDOM`" "`FDOM` declare hol target_rep function domain = `FDOM`"
#guard rejects "finite_mapLib" "wrongTheory"
#guard external? .hol ["Map", "delete"] == none
#guard external? .hol ["Relation", "relId"] == none
#guard external? .isabelle ["Map", "delete"] == some .delete
#guard external? .isabelle ["Relation", "relId"] == some .relId

end Silmaril.Logic.Lem.Library.Collections
