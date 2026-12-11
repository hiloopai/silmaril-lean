module

meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.BoundWrites.Defs
meta import Lean.Data.Json

/-! Run the existing integer editor only through the admitted declaration. -/

meta section

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites
open Silmaril.SQLite.Relational.ForeignKey.BoundWrites
open Lean (Json toJson)

abbrev lang : Resolved.Language :=
  ⟨fun _ => Unit, fun _ => [], Unit, fun _ => 0, fun _ => Unit⟩

abbrev pc : Resolved.Table lang where
  name := "p"
  mode := .strict
  width := 1
  column := parent.column
  layout := .alias 0 .ordinary
  source _ := .supplied none

abbrev cc : Resolved.Table lang where
  name := "c"
  mode := .strict
  width := 1
  column := child.column
  layout := .rowid none
  source _ := .supplied none

def schema (p c : Resolved.Table lang) : Resolved.Schema lang :=
  { relations := { tables := [(p, .ordinary), (c, .ordinary)] } }

def decl (p : Policy) : Declarations := [("c", explicit fk p)]

#guard (prepare? (schema pc cc) []).isNone
#guard (prepare? (schema pc cc) (decl {} ++ decl {})).isNone
#guard (prepare? (schema pc cc) [("p", explicit fk)]).isNone
#guard (prepare? (schema pc cc) [("c", { explicit fk with parentTable := "q" })]).isNone
#guard (prepare? (schema pc cc) [("c", { explicit fk with parentColumns := some ⟨"rowid", []⟩ })]).isNone
#guard (prepare? (schema { pc with layout := .rowid none } cc) (decl {})).isNone
#guard (prepare? (schema { pc with name := "q" } cc) (decl {})).isNone
#guard (prepare? (schema pc { cc with source := fun _ => .supplied (some ()) }) (decl {})).isNone
#guard (prepare? (schema pc { cc with column := fun _ => { name := "k", type := .strict .text } })
  (decl {})).isNone
#guard (validate? (schema pc cc) (decl {}) { defaultKey := some 8 }).isNone

def probe (r : Ready (schema pc cc) ds) (start : Connection Store) (op : Op) : Option Json := do
  let s ← start.beginTx
  let result := r.write s op
  let status ← match result with
    | .ok _ => some "ok"
    | .error .foreignKey => some "fk"
    | _ => none
  let t := result.toOption.getD s
  let d := t.current.db
  return Json.mkObj [
    ("status", toJson status), ("commit", toJson t.commit.isSome),
    ("p", toJson (d.p.rows.map fun p => (show Int64 from p.rowId).toInt)),
    ("c", toJson (d.c.rows.map fun c => (model.asRowId (c.get 0)).map Int64.toInt)),
    ("holds", toJson (fk.holds d.snapshot.tables d.c))]

def policy (deferred del upd : Bool) : Policy :=
  ⟨deferred, if del then .cascade else .noAction, if upd then .cascade else .noAction⟩

def probes (deferred del upd : Bool) : Option (List Json) := do
  let p := policy deferred del upd
  let ds := decl p
  let r ← validate? (schema pc cc) ds { policy := p }
  for wrong in [policy (!deferred) del upd, policy deferred (!del) upd, policy deferred del (!upd)] do
    guard (validate? (schema pc cc) ds { policy := wrong }).isNone
  let start : Connection Store := { enabled := true, current := { db := Store.empty } }
  let orphan ← probe r start (.insertChild 1 (.integer 7))
  let seeded ← (r.write start (.insertParent (.integer 7))).toOption
  let seeded ← (r.write seeded (.insertChild 1 (.integer 7))).toOption
  let deleted ← probe r seeded (.deleteParent 7)
  let updated ← probe r seeded (.updateParent 7 (.integer 8))
  return [orphan, deleted, updated]

def cases : List (Option (List Json)) := do
  let t ← [false, true]
  let d ← [false, true]
  let u ← [false, true]
  return probes t d u

#guard cases.all Option.isSome
#eval IO.println (toJson cases).compress
