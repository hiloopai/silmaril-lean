module

import Silmaril.Logic.Lem.Datatype.Adapter.Thms
import Silmaril.Logic.Lem.Library.Adapter.Defs
meta import Silmaril.Logic.Lem.Datatype.Adapter.Defs
meta import Silmaril.Logic.Lem.Library.Adapter.Defs

/-! # Link the actual scalar and datatype adapters on one carrier table -/

namespace Silmaril.Logic.Lem.Datatype.Adapter.LibraryTests
open Elaboration
open Library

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
