module
import Batteries.Data.Except
import Lean.Data.Json
import Silmaril.Formats.Sqlite.Integrity.OwnerReport.Defs
import Silmaril.Formats.Sqlite.Integrity.LeafOrder.Defs

open Lean (Json toJson)
open Silmaril.Formats Silmaril.Formats.Sqlite
open Integrity (Profile SchemaRow)
open Integrity.OwnerReport
open Integrity.Report (Budget)

private structure IndexHint where
  pos : Nat
  summary : List Json
  terms : List (List Json)
  deriving Lean.FromJson

private structure Hint where
  pos : Nat
  names : List String
  indexes : List IndexHint
  deriving Lean.FromJson

private def fields (xs : List Json) : Option (List Value) := xs.mapM fun
  | .null => some .null
  | .str s => some (.text s)
  | j => do
    let n ← j.getInt?.toOption
    guard ((Int64.ofInt n).toInt == n)
    return .integer (Int64.ofInt n)

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits}

private def position (s : Integrity.WholeImage.Snapshot file limits) (k : Nat) : Option (Slot s) :=
  if h : k < s.forest.objects.length then some ⟨k, h⟩ else none

/-- Test input specifies every position and role, including traversal order.
No SQL parser or inference of clustered columns in the driver. -/
private def owner? (s : Integrity.WholeImage.Snapshot file limits) (h : Hint) : Option (Owner s) := do
  let pos ← position s h.pos
  match h.names with
  | [t, a, v, b] =>
    guard h.indexes.isEmpty
    return ⟨pos, .primary ⟨t, a, v, b⟩⟩
  | [] =>
    let row ← SchemaRow.ofRecord? (cell s pos).record
    let d ← Schema.LeafCatalog.bind? row
    let xs ← h.indexes.mapM fun i => do
      let k ← position s i.pos
      let c := cell s k
      let r ← SchemaRow.ofRecord? c.record
      let obs : Schema.IndexMetadata.Observation := ⟨c.record, ← fields i.summary, ← i.terms.mapM fields⟩
      let index ← (Integrity.Resolved.bindIndex [d.val] [obs] c r).toOption
      return Secondary.mk k index
    return ⟨pos, .rowid d.val xs⟩
  | _ => none

private def supply (hints : List Hint) (s : Integrity.WholeImage.Snapshot file limits) :
    Except Stop (Plan s) := do
  let some owners := hints.mapM (owner? s) | throw .declaration
  certify s owners

private def probe (file : Bytes) (hints : List Hint) : IO Json := do
  let .error (.physical (.tree 1 (.limit _))) :=
    run file {maxPages := 0} (supply hints) .quick .unlimited
    | throw (IO.userError "lost reader limit")
  let modes := [("quick_check", Profile.quick), ("integrity_check", .full)]
  if let .error e := run file {} (supply hints) .full .unlimited then
    for (_, p) in modes do
      for m in [Budget.limited 1, .limited 2, .limited 0, .unlimited] do
        unless run file {} (supply hints) p m == .error e do
          throw (IO.userError "stop changed")
    return Json.mkObj [("stop", toJson (reprStr e))]
  let s ← IO.ofExcept ((Integrity.WholeImage.read file).mapError reprStr)
  let a ← IO.ofExcept ((supply hints s).mapError reprStr)
  let gs ← IO.ofExcept ((inspect a).mapError reprStr)
  let roots := (a.owners.flatMap Owner.slots).map (fun i => (tree s i).root)
  let groups := gs.map fun g => Json.mkObj [("counts", toJson (g.counts.map (·.message))),
    ("rows", toJson (g.rows.map (·.message)))]
  let mut out := [("roots", toJson (roots ++ [1])), ("groups", toJson groups)]
  for (mode, p) in modes do
    let total := (Integrity.Report.project p (trace gs)).length
    let caps := List.range 10 ++ (if total > 100 then [99, 100, 101, total-1, total, total+1] else [])
    let budgets := [("default", Budget.limited Integrity.Report.defaultLimit), ("all", .unlimited)] ++
      caps.map (fun n => (toString n, Budget.limited n))
    let mut views := []
    for (key, m) in budgets do
      let v ← IO.ofExcept ((check a p m).mapError reprStr)
      unless v == Integrity.Report.observe p m (trace gs) do
        throw (IO.userError "lost issue tag or ordinal")
      if key == "default" then
        unless run file {} (supply hints) p == .ok v do throw (IO.userError "byte entry disagrees")
      views := (key, toJson (v.rows, v.total, v.truncated)) :: views
    out := (mode, Json.mkObj views) :: out
  return Json.mkObj out

private def leafProbe (file base : Bytes) (pos : Nat) (hints : List Hint) : IO Json := do
  let s ← IO.ofExcept ((Integrity.WholeImage.read base).mapError reprStr)
  let a ← IO.ofExcept ((supply hints s).mapError reprStr)
  let some bad := position s pos | throw (IO.userError "no such position")
  let .error (.physical (.tree 1 (.limit _))) :=
    Integrity.LeafOrder.inspect a bad file {maxPages := 0}
    | throw (IO.userError "lost physical limit")
  match Integrity.LeafOrder.inspect a bad file with
  | .error e => return Json.mkObj [("stop", toJson (reprStr e))]
  | .ok d =>
    let .error (.layout root) := Integrity.WholeImage.read file
      | throw (IO.userError "lost strict stop")
    unless root == (tree s bad).root do throw (IO.userError "wrong damaged root")
    let b := d.batch
    let mut out := [("ids", toJson (d.ids.map Int64.toInt)), ("root", toJson root),
      ("cells", toJson (b.physical.map (·.cell)))]
    for (mode, p) in [("quick_check", Profile.quick), ("integrity_check", .full)] do
      let budgets := [("default", Budget.limited Integrity.Report.defaultLimit), ("all", .unlimited)] ++
        (List.range 10).map (fun k => (toString k, Budget.limited k))
      let views := budgets.map fun (key, m) =>
        let v := b.observe p m
        (key, toJson (v.render, v.atoms.length))
      out := (mode, Json.mkObj views) :: out
    return Json.mkObj out

public def main (args : List String) : IO Unit := do
  let hints ← IO.ofExcept ((Json.parse (← (← IO.getStdin).getLine)).bind Lean.fromJson?)
  match args with
  | [path] => IO.println (← probe ⟨← IO.FS.readBinFile path⟩ hints).compress
  | ["--leaf", path, base, slot] =>
    let some k := slot.toNat? | throw (IO.userError "expected slot")
    IO.println (← leafProbe ⟨← IO.FS.readBinFile path⟩ ⟨← IO.FS.readBinFile base⟩ k hints).compress
  | _ => throw (IO.userError "expected fixture or --leaf fixture template slot")
