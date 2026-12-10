module

import Silmaril.Logic.Lem.Library.Collections.Adapter.Thms
import Silmaril.Logic.Lem.Library.Collections.Catalog.Executable
import Silmaril.Logic.Lem.Datatype.Adapter.Defs
meta import Silmaril.Logic.Lem.Library.Collections.Adapter.Defs
meta import Silmaril.Logic.Lem.Library.Collections.Catalog.Executable
meta import Silmaril.Logic.Lem.Datatype.Adapter.Defs

/-! # Imported set and map operations in a typed Lem client -/

namespace Silmaril.Logic.Lem.Library.Collections
open Core Elaboration

-- Pinned declarations from library/{basic_classes,set,set_extra,map}.lem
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
open import Basic_classes Set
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
val domain : forall 'k 'v. MapKeyType 'k, SetType 'k => map 'k 'v -> set 'k
declare isabelle target_rep function domain = `Map.dom`
declare hol target_rep function domain = `FDOM`
val (union) : forall 'k 'v. MapKeyType 'k => map 'k 'v -> map 'k 'v -> map 'k 'v
declare isabelle target_rep function (union) = infix `++`
declare hol target_rep function (union) = `FUNION`")

private def client := ("client.lem", "
open import Basic_classes Set Set_extra Map
val merge : map bool bool -> map bool bool -> map bool bool
let merge x y = x union y
assert emptyDomain : Set.member true (domain (Map.empty : map bool bool))
assert universe : Set.member false (difference universal Set.empty)")

private def files : Sources := [client, extra, maps, sets, classes]

private def observe {r D fs} (h : Carriers D) (d : DevelopmentWith r D fs) : Check (List Bool) := do
  let some ⟨q, c⟩ := d.world.lookup ["Client", "merge"] | reject default "missing client"
  let u : Ty 0 := mapTy .bool .bool
  if eq : q = ⟨0, .arr u (.arr u u)⟩ then
    let f := d.world.runtimeAt (D := D) d.files.extension.types_eq ⟨0, .arr u (.arr u u)⟩ (eq ▸ c) Fin.elim0
    let e := h.table Fin.elim0 .bool .bool
    let m := e.symm (fun _ => some true)
    let n := e.symm (fun _ => some false)
    let some v := e (f m n) true | reject default "lost key"
    return v :: d.claims.map Claim.run
  else reject default "incorrect client scheme"

private def run (t : Surface.Target) (ss : Sources) : Check (List Bool) := do
  let fs ← parseSources ss
  let base := (TypeModel.unit.bind mapHead mapMeaning).bind Sugar.Sets.head Sugar.Sets.meaning
  (Datatype.Adapter.prepareOver t base fs [mapHead, Sugar.Sets.head] (Sugar.Sets.head :: scalarTypes)).bind fun x =>
    let P := x.plan
    let h : Carriers P.types := ⟨x.agrees _ (by decide), x.agrees _ (by decide)⟩
    let a := (P.adapter t).combine (Classes.Adapter.adapter t P.types) rfl
    let cls := Component.right (D := P.types) (a := P.rules t) (b := Classes.Adapter.rules t) rfl
    (linkFilesWith _ _ (over (h.executable t none) a cls (some ⟨h.maps⟩)).hooks fs).bind (observe h)

#guard (run .hol files).toOption == some [true, false, true]
#guard (run .isabelle files).toOption == some [false, false, true]

private def rejects (old new : String) : Bool :=
  ! (run .hol (files.map fun (path, text) => (path, text.replace old new))).isOk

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
