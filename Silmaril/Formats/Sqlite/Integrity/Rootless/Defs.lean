module
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Report

/-! Opt-in integrity checking for catalogs with ordinary views and triggers.
The source retains the entire catalog and all rooted assemblies. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Rootless

open BTree.Wire.Tree (Limits Assembly)
open WholeImage (Stop ReadTree rootOf? tableCells? edgesOf)

def declaration? (cell : Cell) : Option SchemaRow := do
  let row ← SchemaRow.ofRecord? cell.record
  guard (row.rootPage == 0 && !row.sql.isEmpty && !row.name.isEmpty)
  guard ((row.type == "view" && decide (SameName row.name row.tableName)) ||
    (row.type == "trigger" && !row.tableName.isEmpty))
  return row

/-- Trusted interpretation of stored objects and explicit permission for
each rootless declaration, including its name, owner and SQL. -/
structure Schema where
  stored : Report.Schema
  accepts : SchemaRow → Bool := fun _ => false

variable {file : Bytes} {limits : Limits}

def rooted (cells : List Cell) : List Cell := cells.filter fun c => (rootOf? c).isSome

/-- Layout and traversal evidence only. Ownership can still fail. -/
structure Source (file : Bytes) (limits : Limits) where
  free : Freelist.Evidence
  admitted : Freelist.admitBytes file = .ok free
  header : WholeImage.headerOk free.image = true
  schema : ReadTree free.image limits
  cells : List Cell
  objects : List (Cell × ReadTree free.image limits)
  schemaRoot : schema.assembly.root = 1
  complete : tableCells? schema.assembly = some cells
  recognized : ∀ c ∈ cells, (rootOf? c).isSome ∨ (declaration? c).isSome
  retained : objects.map Prod.fst = rooted cells
  roots : ∀ obj ∈ objects, rootOf? obj.1 = some obj.2.assembly.root

def prepare (file : Bytes) (limits : Limits := {}) : Except Stop (Source file limits) :=
  match hf : Freelist.admitBytes file with
  | .error why => .error (.admission why)
  | .ok free =>
    if hh : WholeImage.headerOk free.image = true then do
      let schema ← WholeImage.readTree free.image limits 1
      let some cells := tableCells? schema.assembly | throw .catalog
      let objects ← (rooted cells).mapM fun cell => do
        let some root := rootOf? cell | throw .catalog
        return (cell, ← WholeImage.readTree free.image limits root)
      if h : schema.assembly.root = 1 ∧ tableCells? schema.assembly = some cells ∧
          (∀ c ∈ cells, (rootOf? c).isSome ∨ (declaration? c).isSome) ∧
          objects.map Prod.fst = rooted cells ∧
          ∀ obj ∈ objects, rootOf? obj.1 = some obj.2.assembly.root then
        return ⟨free, hf, hh, schema, cells, objects, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
      else throw .catalog
    else .error .header

def Source.trees (s : Source file limits) : List Assembly :=
  s.schema.assembly :: s.objects.map (·.2.assembly)

def Source.claims (s : Source file limits) : Ownership.Claims :=
  s.free.claimsWith (s.trees.map Assembly.treeClaim) (s.trees.flatMap Assembly.overflowClaims)

def Source.ownership (s : Source file limits) : Except Stop Unit :=
  WholeImage.checkOwnership s.free s.claims.trees s.claims.chains (edgesOf s.trees)

/-- Restrict logical admission to a small, fresh schema. A trigger must
name a stored table. The caller validates the declaration's meaning. -/
def catalog (schema : Schema) (cells : List Cell) : Except Stop (List SchemaRow) := do
  let some rows := cells.mapM (fun c => SchemaRow.ofRecord? c.record)
    | throw (.unsupported "declaration")
  unless decide (rows.map fun r => nameKey r.name).Nodup do throw .catalog
  for r in rows do
    if r.rootPage == 0 then
      unless schema.accepts r do throw (.unsupported "rootless declaration")
      if r.type == "trigger" then
        unless rows.any (fun t => t.type == "table" && decide (SameName t.name r.tableName)) do
          throw .catalog
  if (rows.filter fun r => r.type == "table" || r.type == "view").length ≥ 4 then
    throw (.unsupported "schema hash order")
  return rows

/-- Logical evidence can be used to render diagnostics even on a source
that fails ownership. Only Checked combines both obligations. -/
structure Logical (schema : Schema) (s : Source file limits) where
  rows : List SchemaRow
  declarations : catalog schema s.cells = .ok rows
  tables : List Report.TableData
  projected : WholeImage.materializeObjects schema.stored s.objects = .ok tables
  trace : List Report.Issue
  produced : WholeImage.issues schema.stored tables = .ok trace
  quick : Report.project .quick trace = [] ↔ WholeImage.Quick schema.stored tables
  full : trace = [] ↔ WholeImage.Full schema.stored tables

def interpret (schema : Schema) (s : Source file limits) : Except Stop (Logical schema s) :=
  match hc : catalog schema s.cells with
  | .error why => .error why
  | .ok rows =>
    match hm : WholeImage.materializeObjects schema.stored s.objects with
    | .error why => .error why
    | .ok ts => match hi : WholeImage.issues schema.stored ts with
      | .error why => .error why
      | .ok xs =>
        if h : (Report.project .quick xs = [] ↔ WholeImage.Quick schema.stored ts) ∧
            (xs = [] ↔ WholeImage.Full schema.stored ts)
        then .ok ⟨rows, hc, ts, hm, xs, hi, h.1, h.2⟩ else .error .disagreement

structure Checked (schema : Schema) (file : Bytes) (limits : Limits) where
  source : Source file limits
  owned : source.ownership = .ok ()
  logical : Logical schema source

def inspect (schema : Schema) (s : Source file limits) : Except Stop (Checked schema file limits) :=
  match ho : s.ownership with
  | .error why => .error why
  | .ok () => (interpret schema s).map fun l => ⟨s, ho, l⟩

def scan (schema : Schema) (file : Bytes) (limits : Limits := {}) :
    Except Stop (Checked schema file limits) := do
  inspect schema (← prepare file limits)

def run (schema : Schema) (file : Bytes) (profile : Profile)
    (budget : Report.Budget := .limited Report.defaultLimit) (limits : Limits := {}) :
    Except Stop Report.View :=
  (scan schema file limits).map fun c => Report.observe profile budget c.logical.trace

end Silmaril.Formats.Sqlite.Integrity.Rootless
