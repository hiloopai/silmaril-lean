module

public meta import Silmaril.Formats.Sqlite.Schema.ForeignKeyImage.Defs
public meta import Lean.Data.Json

/-! Model observations on disposable, closed main database images. -/

meta section

open Silmaril.Formats.Sqlite.Integrity.WholeImage (read)
open Silmaril.Formats.Sqlite.Schema.ForeignKeyImage
open Silmaril.SQLite.Relational Silmaril.SQLite.Relational.ForeignKey IntegerWrites
open Lean (Json toJson)

public abbrev imageLanguage : Resolved.Language :=
  ⟨fun _ => Unit, fun _ => [], Unit, fun _ => 0, fun _ => Unit⟩

private abbrev cc : Resolved.Table imageLanguage where
  name := "c"
  mode := .strict
  width := 1
  column := child.column
  layout := .rowid none
  source _ := .supplied none

private abbrev pc : Resolved.Table imageLanguage :=
  { cc with name := "p", column := parent.column, layout := .alias 0 .ordinary }

private def metadata (p : Resolved.Table imageLanguage) : Resolved.Schema imageLanguage :=
  { relations := { tables := [(p, .ordinary), (cc, .ordinary)] } }

-- These shape refusals do not depend on a decoder or SQLite producing the cells.
example (id x : Int64) : parent? ⟨0, 0, 0, some id, [some (.integer x)]⟩ = none := rfl
example (id : Int64) : child? ⟨0, 0, 0, some id, [none, some .null]⟩ = none := rfl
example : child? ⟨0, 0, 0, none, [some .null]⟩ = none := rfl

private def state (d : Store) : Json :=
  Json.mkObj [
    ("p", toJson (d.p.rows.map fun r => (show Int64 from r.rowId).toInt)),
    ("c", toJson (d.c.rows.map fun r => ((show Int64 from r.rowId).toInt,
      (model.asRowId (r.get 0)).map Int64.toInt))),
    ("holds", toJson (fk.holds d.snapshot.tables d.c))]

private def probe {ds : BoundWrites.Declarations} (r : BoundWrites.Ready (metadata pc) ds)
    (d : Store) (op : Op) : Except String Json := do
  let start : Connection Store := { current := { db := d }, enabled := true }
  let some tx := start.beginTx | throw "BEGIN"
  let (accepted, after) ← match r.write tx op with
    | .ok t => pure (true, t)
    | .error .foreignKey | .error .restricted => pure (false, tx)
    | .error e => throw (reprStr e)
  return Json.mkObj [("accepted", toJson accepted), ("state", state after.current.db),
    ("commit", toJson after.commit.isSome)]

private def other : Action → Action
  | .cascade => .noAction
  | _ => .cascade

private def observe (file : Silmaril.Formats.Bytes) : Except String Json := do
  let s ← match read file with
    | .ok s => pure s
    | .error .catalog => return toJson "physical catalog refusal"
    | .error e => throw (reprStr e)
  let some b := inspect? s (metadata pc) | return toJson "profile refusal"
  if (inspect? s (metadata { pc with layout := .rowid none })).isSome then
    throw "accepted missing rowid alias"
  let pol := b.ready.config.policy
  for wrong in [{ pol with deferred := !pol.deferred },
                { pol with onDelete := other pol.onDelete },
                { pol with onUpdate := other pol.onUpdate }] do
    if (b.ready.check? { policy := wrong }).isSome then throw "accepted mismatched policy"
  let ops := if fk.holds b.db.snapshot.tables b.db.c then
    [Op.insertChild 77 (.integer 99), .deleteParent 7, .updateParent 7 (.integer 8)]
    else []
  let probes ← ops.mapM (probe b.ready b.db)
  return Json.mkObj [
    ("sources", toJson b.catalog.sources), ("state", state b.db),
    ("roots", toJson [b.catalog.c.2.assembly.root, b.catalog.p.2.assembly.root]),
    ("deferred", toJson pol.deferred), ("delete", toJson (Resolved.ForeignKeySource.actionSQL pol.onDelete)),
    ("update", toJson (Resolved.ForeignKeySource.actionSQL pol.onUpdate)), ("probes", toJson probes)]

public def main (args : List String) : IO Unit := do
  for path in args do
    let result ← IO.ofExcept (observe ⟨← IO.FS.readBinFile path⟩)
    IO.println result.compress
