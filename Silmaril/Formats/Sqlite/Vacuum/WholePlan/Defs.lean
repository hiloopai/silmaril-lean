module

public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Report
public import Silmaril.Formats.Sqlite.Vacuum.InPlace.Defs

/-! Pure rollback candidates relative to one trusted interpretation.
Reuse the canonical full scan's catalog, row and index assemblies on
each image. This module provides no pager or publication authority. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.WholePlan

open BTree.Wire.Tree (Assembly Limits)
open Integrity hiding SchemaRow Object

inductive Failure where
  | stopped (why : WholeImage.Stop)
  | issues (view : Report.View)
  | rebuild (why : Error)
  | binding
  | transition
  deriving Repr

/-- Project the in-order sequence without treating table separators as
records or dropping index records stored on interior pages. -/
def contents (a : Assembly) : Contents :=
  match a.family with
  | .table => .table (a.entries.filterMap fun
      | .tableRow key raw => some (key, .ofList raw)
      | _ => none)
  | .index => .index (a.entries.filterMap fun
      | .indexRecord raw => some (.ofList raw)
      | _ => none)

/-- The root is compared within each file. Source and output may give
the same declaration different physical roots. -/
def bound (schema : Report.Schema) (row : SchemaRow) (cell : Integrity.Cell)
    (a : Assembly) : Bool :=
  match Integrity.objectOf? schema.interp cell with
  | none => false
  | some obj =>
      cell.rowid == some row.rowid && row.type == obj.row.type &&
      row.name == obj.row.name && row.tableName == obj.row.tableName &&
      row.sql == some obj.row.sql && row.rootPage == obj.row.rootPage &&
      row.rootPage == a.root && a.family == obj.definition.kind

def project {file : Bytes} {limits : Limits} (schema : Report.Schema)
    (s : WholeImage.Snapshot file limits) : Except Failure Supported := do
  let image := s.free.image
  let headerPrefix ← (firstPageHeader image).mapError Failure.rebuild
  let .table rows := contents s.forest.schema.assembly | throw .binding
  unless rows.length == s.forest.objects.length do throw .binding
  let objects ← (rows.zip s.forest.objects).mapM fun (raw, cell, t) => do
    let some row := schemaRow? image.header.encoding raw | throw .binding
    let a := t.assembly
    unless bound schema row cell a do throw .binding
    pure (Object.mk row (some ⟨contents a, a.treeClaim, a.overflowClaims⟩))
  pure ⟨image, headerPrefix, objects⟩

structure Verified (schema : Report.Schema) (file : Bytes) (limits : Limits) where
  checked : WholeImage.Checked schema file limits
  scanned : WholeImage.scan schema file limits = .ok checked
  full : WholeImage.run schema file .full .unlimited limits = .ok ⟨[], 0⟩
  db : Supported
  decoded : project schema checked.snapshot = .ok db

def verify (schema : Report.Schema) (file : Bytes) (limits : Limits) :
    Except Failure (Verified schema file limits) :=
  match hs : WholeImage.scan schema file limits with
  | .error why => .error (.stopped why)
  | .ok c =>
    let v := Report.observe .full .unlimited c.trace
    if hv : v = ⟨[], 0⟩ then
      match hd : project schema c.snapshot with
      | .error why => .error why
      | .ok db =>
        have full : WholeImage.run schema file .full .unlimited limits = .ok ⟨[], 0⟩ := by
          unfold WholeImage.run
          rw [hs]
          exact congrArg Except.ok hv
        .ok ⟨c, hs, full, db, hd⟩
    else .error (.issues v)

structure Candidate (schema : Report.Schema) (source : Bytes) (limits : Limits) where
  bytes : Bytes
  before : Verified schema source limits
  after : Verified schema bytes limits
  preserved : InPlace.Transition before.db after.db
  ordinary : before.db.image.header.autoVacuum = false ∧ after.db.image.header.autoVacuum = false

def finish {schema : Report.Schema} {source : Bytes} {limits : Limits}
    (before : Verified schema source limits) (bytes : Bytes) :
    Except Failure (Candidate schema source limits) := do
  let after ← verify schema bytes limits
  if h : InPlace.Transition before.db after.db ∧
      before.db.image.header.autoVacuum = false ∧ after.db.image.header.autoVacuum = false then
    return ⟨bytes, before, after, h.1, h.2⟩
  else throw .transition

def prepare (schema : Report.Schema) (source : Bytes) (limits : Limits := {}) :
    Except Failure (Candidate schema source limits) := do
  let before ← verify schema source limits
  let draft ← (encodeSupported before.db).mapError Failure.rebuild
  finish before (InPlace.advanceCounter before.db.image.header.changeCounter draft)

end Silmaril.Formats.Sqlite.Vacuum.WholePlan
