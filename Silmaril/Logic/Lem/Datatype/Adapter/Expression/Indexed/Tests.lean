module

import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Indexed.Thms
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Supplied indexed fields, first-class constructors and conflicting unused values -/

namespace Silmaril.Logic.Lem.Datatype.Adapter.IndexedTests
open Elaboration

private def source (extra : String) : Sources := [
  ("base.lem", "type tri = bool * bool * bool
type nest = bool * (bool * bool)
type mark ''k = <| flag : bool |>
type row ''m 'a ''n = mark ''n * 'a * mark (''m + 1)
type cell ''p 'a ''q = <| slot : row ''q 'a ''p; extra : tri |>
type outer ''q 'a = <| item : cell 1 'a ''q |>
type pack ''p 'a ''q = Vacant | Make of (row ''q 'a ''p) * tri

val one : mark 1
let one = <| flag = true |>
val two : mark 2
let two = <| flag = false |>
let t = (false,true,false)
let n = (false,(true,false))
val r : cell 1 tri 1
let r = <| slot = (one,t,two); extra = t |>
val box : outer 1 tri
let box = <| item = r |>"),
  ("bridge.lem", "import Base
module A = Base
include A"),
  ("use.lem", "open import Bridge\n" ++ extra)]

private def use := "val old : row 1 tri 1
let old = box.item.slot
val newer : cell 1 tri 1
let newer = <| box.item with A.extra = (true,false,false) |>
val local : cell 1 nest 1
let local = <| A.slot = (one,n,two); A.extra = t |>
val a : pack 1 tri 1
let a = A.Make old newer.extra
val b : pack 1 nest 1
let b = Make local.slot t
val f : tri -> pack 1 tri 1
let f = Make old
val g : row 1 nest 1 -> tri -> pack 1 nest 1
let g = Make
val z : pack 1 tri 1
let z = A.Vacant
assert outer_first : match newer.slot with ((x : mark 1),_,_) -> x.flag end
assert preserved : match r.extra with (_,q,_) -> q end
assert flag : match a with Vacant -> false | Make _ (q,_,_) -> q end
assert flat : match f t with Vacant -> false | Make (_,(_,q,_),_) _ -> q end
assert nested : match g local.slot t with Vacant -> false | Make (_,(_,(q,_)),_) _ -> q end
assert last : match b with Vacant -> true | Make (_,_,x) _ -> x.flag end
assert empty : match z with Vacant -> true | Make _ _ -> false end"

private def conflicts : List String := [
  "val x : cell 1 tri 1 let x = <| slot = (one,t,two); extra = n |>",
  "let x = <| r with A.slot = (one,n,two) |>",
  "let x = <| r with A.slot = (one,(t,two)) |>",
  "let x = <| r with A.slot = (two,t,one) |>",
  "let x = <| r with extra = n |>",
  "val x : nest let x = r.extra",
  "val x : pack 1 tri 1 let x = A.Make (one,n,two) t",
  "val x : pack 1 tri 1 let x = A.Make (one,(t,two)) t",
  "val x : pack 1 tri 1 let x = A.Make box.item.slot n",
  "val x : pack 1 tri 1 let x = Make (two,t,one) t",
  "val f : nest -> pack 1 tri 1 let f = Make box.item.slot",
  "val g : row 1 nest 1 -> tri -> pack 1 tri 1 let g = A.Make"]

private def observations (t : Surface.Target) (extra : String) : Check (List Bool) :=
  (Standard.linkSources t (source extra)).map fun v => v.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (observations t use).toOption == some [true,true,true,true,true,false,true] &&
    conflicts.all fun input => match observations t input with
      | .error e => e.span.start.file == "use.lem" && e.message.contains "grouping"
      | .ok _ => false

open scoped Shallow
set_option maxRecDepth 60000

-- Two types that erase to the same Core product. The invalid
-- declarations are never projected, matched or used in a claim.
private def types := lem_files% ["base.lem" =>
  "type t = bool * bool * bool
   type v ''n = Make of t
   type r ''n = <| fld : t |>"]
private def good := lem_files% ["use.lem" =>
  "open import Base val c : v 1 let c = Make (true,false,true)
   val x : r 1 let x = <| fld = (true,false,true) |>
   let y = <| x with fld = (false,true,true) |>"]
private def badCtor := lem_files% ["use.lem" =>
  "open import Base val c : v 1 let c = Make (true,(false,true))"]
private def badLiteral := lem_files% ["use.lem" =>
  "open import Base val x : r 1 let x = <| fld = (true,(false,true)) |>"]
private def badUpdate := lem_files% ["use.lem" =>
  "open import Base val x : r 1 let x = <| fld = (true,false,true) |>
   let y = <| x with fld = (false,(true,true)) |>"]

private def diagnostic (xs : List Surface.File) : Option String :=
  match Standard.linkFiles .hol (types.val ++ xs) with
  | .ok _ => none
  | .error e => some e.message

private theorem accepts : diagnostic good.val = none := by lem_rfl

private theorem rejects_constructor :
    diagnostic badCtor.val = some "conflicting source tuple grouping" := by lem_rfl

private theorem rejects_literal :
    diagnostic badLiteral.val = some "unknown or conflicting source grouping for record fields" := by lem_rfl

private theorem rejects_update :
    diagnostic badUpdate.val = some "unknown or conflicting source grouping for record fields" := by lem_rfl

end Silmaril.Logic.Lem.Datatype.Adapter.IndexedTests
