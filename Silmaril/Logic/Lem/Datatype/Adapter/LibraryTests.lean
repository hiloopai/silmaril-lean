module

import Silmaril.Logic.Lem.Datatype.Adapter.Thms
import Silmaril.Logic.Lem.Library.Collections.Types.Defs
import Silmaril.Logic.Lem.Library.Adapter.Defs
meta import Silmaril.Logic.Lem.Datatype.Adapter.Defs
meta import Silmaril.Logic.Lem.Library.Adapter.Defs

/-! # Link the actual scalar and datatype adapters on one carrier table -/

namespace Silmaril.Logic.Lem.Datatype.Adapter.LibraryTests
open Elaboration
open Library

private def num : Namespace :=
  .table ["Num"] [] [] { types := [("integer", Scalar.head ["Num"] "integer")] }

private def integerRef (args : List Surface.Ty) : Surface.Ty :=
  ⟨default, .app ⟨⟨default, "integer"⟩, []⟩ args⟩

-- The declared integerSqrt type must reduce to the library type by reflexivity.
example (ps : List String) :
    ((lowerTypeIn num ps 2 ⟨default, .arrow (integerRef []) (integerRef [])⟩).toOption.map
      Subtype.val) = some (.arr Scalar.integer Scalar.integer) := rfl

#guard !(lowerTypeIn num [] 2 (integerRef [integerRef []])).isOk

private abbrev setHead : Core.TypeCtor := ⟨[], "set", 1, 0⟩

private def sets : Namespace := .table [] [] [] {types := [("set", setHead)]}

private def setRef (args : List Surface.Ty) : Surface.Ty :=
  ⟨default, .app ⟨⟨default, "set"⟩, []⟩ args⟩

-- Without a profile binding, the formal parameter must still reduce under
-- the nominal argument binder when the declared type is instantiated.
example {n} (a : Core.Ty n) :
    ((lowerTypeIn sets ["a"] 2 (setRef [⟨default, .var "a"⟩])).toOption.map
      (fun t => t.val.subst (fun _ => a))) = some (.named setHead Fin.elim0 (fun _ => a)) := rfl

#guard !(lowerTypeIn sets [] 2 (setRef [])).isOk

private def maps : Namespace := .table ["Map"] [] [] {types := [("map", Collections.mapHead)]}

private def mapRef (xs : List Surface.Ty) : Surface.Ty :=
  ⟨default, .app ⟨⟨default, "map"⟩, []⟩ xs⟩

private def formals := mapRef [⟨default, .var "k"⟩, ⟨default, .var "v"⟩]

-- Map.all_0 specializes a signed, unprofiled map at nat keys and
-- Boolean values. Its class instances must preserve this order.
example {n} (k v : Core.Ty n) :
    ((lowerTypeIn maps ["k", "v"] 2 formals).toOption.map
      (fun t => t.val.subst (Core.args₂ k v))) = some (Collections.mapTy k v) := rfl

example : (Collections.mapTy (.param 0) (.param 1)).subst (Core.args₂ .nat .bool) =
    Collections.mapTy (n := 0) .nat .bool := rfl

example : decide (Collections.mapTy (n := 0) .nat .bool = Collections.mapTy .bool .nat) = false := rfl

#guard !(lowerTypeIn maps ["k"] 2 (mapRef [⟨default, .var "k"⟩])).isOk

private def run (t : Surface.Target) (ss : Sources) : Check (List Bool) := do
  let files ← parseSources ss
  (prepareOver t (Scalar.types .unit) files Scalar.heads).bind fun p =>
    let valid := (Scalar.realizes_types .unit).congr p.agrees
    let hooks := ((p.plan.adapter t).combine (Library.Adapter.adapterAt t valid) rfl).hooks
    (linkFilesWith _ p.plan.types hooks files).map fun b => b.claims.map (·.run)

private def strings := ("string.lem", "val stringLength : string -> nat")
private def nums := ("num.lem", "type integer val natLess : nat -> nat -> bool")
private def records := ("records.lem", "
open import Num String
type status = | OK | Fault of integer
type item 'a = <| value : 'a; label : string; state : status |>
let a = <| value = true; state = OK; label = \"é\" |>
let b = <| a with label = \"a\" |>
assert kept : b.value
assert shorter : natLess (stringLength b.label) (stringLength a.label)
assert unchanged : natLess (stringLength a.label) (stringLength b.label)
")

#guard (run .hol [records, nums, strings]).toOption == some [true, true, false]
#guard (run .isabelle [records, strings, nums]).toOption == some [true, true, false]
#guard !(run .hol [("num.lem", "type integer = | Forged")]).isOk
#guard !(run .hol [("test.lem", "type t = | Use of Num.integer")]).isOk

end Silmaril.Logic.Lem.Datatype.Adapter.LibraryTests
