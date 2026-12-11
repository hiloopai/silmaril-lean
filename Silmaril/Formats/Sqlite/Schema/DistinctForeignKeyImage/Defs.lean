module

public import Silmaril.Formats.Sqlite.Schema.ForeignKeyImage.Defs
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Distinct.Defs

/-! A closed main image with two independently timed NO ACTION references.
Catalog order, clause order, diagnostic ids and executor slots are separate. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage

open Integrity (Cell SchemaRow)
open Integrity.WholeImage (Snapshot tableCells?)
open ForeignKeyImage (Object Named)
open Silmaril.SQLite.Relational Silmaril.SQLite.Relational.ForeignKey IntegerWrites
open Resolved.ForeignKeySource (Sources)
open BoundWrites (Declarations)

structure Profile where
  qFirst : Bool
  pDeferred : Bool
  qDeferred : Bool
  deriving DecidableEq

def Profile.timing (a : Profile) : Distinct.Timing
  | .p => a.pDeferred
  | .q => a.qDeferred

def Profile.swap (a : Profile) : Profile := { a with qFirst := !a.qFirst }

def Profile.first (a : Profile) : Distinct.Name := if a.qFirst then .q else .p
def Profile.second (a : Profile) : Distinct.Name := if a.qFirst then .p else .q

def Profile.names (a : Profile) : List Distinct.Name :=
  [a.first, a.second]

/-- Source order in the child CREATE. The executor always observes p then q. -/
def engineSlot : Distinct.Name → Nat
  | .p => 0
  | .q => 1

def Profile.slot (a : Profile) (n : Distinct.Name) : Nat :=
  if n = a.first then 0 else 1

/-- SQLite 3.54.1 prepends clauses and numbers the resulting list from zero. -/
def Profile.fkid (a : Profile) (n : Distinct.Name) : Nat := 1 - a.slot n

def Profile.decl (a : Profile) (n : Distinct.Name) : Declaration (Fin 1) :=
  explicit (Distinct.key n) { deferred := a.timing n }

def Profile.declarations (a : Profile) : Declarations :=
  a.names.map fun n => ("c", a.decl n)

def Profile.clause (a : Profile) (n : Distinct.Name) : String :=
  "FOREIGN KEY(k) REFERENCES " ++ n.table ++ "(id) " ++
    if a.timing n then "DEFERRABLE INITIALLY DEFERRED" else ""

/-- Exactly eight complete catalog triples. Both actions are omitted. -/
def Profile.sources (a : Profile) : Sources :=
  [("c", some ("CREATE TABLE c(k INTEGER, " ++
    a.clause a.first ++ ", " ++ a.clause a.second ++ ") STRICT")),
   ("p", some "CREATE TABLE p(id INTEGER PRIMARY KEY) STRICT"),
   ("q", some "CREATE TABLE q(id INTEGER PRIMARY KEY) STRICT")]

def recognize? (rows : Sources) : Option Profile :=
  let bits := [false, true]
  let profiles := bits.flatMap fun order => bits.flatMap fun p =>
    bits.map fun q => Profile.mk order p q
  profiles.find? fun a => rows == a.sources

/-- Diagnostics reuse the catalog resolver. An unsupported lookup is never
reported as an empty violation list. -/
def Profile.reports (a : Profile) (db : Distinct.Store) (n : Distinct.Name) :=
  diagnostics model sem db.snapshot [] "c" db.c (a.decl n) (a.fkid n)

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}

structure Catalog (s : Snapshot file limits) where
  c : Object s
  p : Object s
  q : Object s
  cSQL : String
  pSQL : String
  qSQL : String
  child : Named c "c" cSQL
  pNamed : Named p "p" pSQL
  qNamed : Named q "q" qSQL
  distinct : [c.2.assembly.root, p.2.assembly.root, q.2.assembly.root].Nodup
  complete : s.forest.objects.Perm [c, p, q]

def Catalog.sources (k : Catalog s) : Sources :=
  [("c", some k.cSQL), ("p", some k.pSQL), ("q", some k.qSQL)]

def Catalog.target (k : Catalog s) : Distinct.Name → Object s
  | .p => k.p
  | .q => k.q

/-- Sort whole objects to preserve their attached assemblies. Even a failed
schema projection stays in the list until the explicit shape check. -/
def catalog? (s : Snapshot file limits) : Option (Catalog s) := do
  guard (s.forest.objects.length == 3)
  let name := fun obj : Object s => ((SchemaRow.ofRecord? obj.1.record).map (·.name)).getD ""
  let le := fun x y => decide (name x ≤ name y)
  match h : s.forest.objects.mergeSort le with
  | [c, p, q] => do
    let x ← SchemaRow.ofRecord? c.1.record
    let y ← SchemaRow.ofRecord? p.1.record
    let z ← SchemaRow.ofRecord? q.1.record
    if ok : Named c "c" x.sql ∧ Named p "p" y.sql ∧ Named q "q" z.sql ∧
        [c.2.assembly.root, p.2.assembly.root, q.2.assembly.root].Nodup then
      some ⟨c, p, q, x.sql, y.sql, z.sql, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2,
        h ▸ (List.mergeSort_perm _ le).symm⟩
    else none
  | _ => none

def child? (cell : Cell) : Option (TableRow model Distinct.child) :=
  (ForeignKeyImage.child? cell).map fun r => TableRow.ofCells r.rowId (fun _ => r.cell 0)

/-- The row representation and scalar slot checks are unchanged. Local
validity is checked against the two-FK child schema. -/
def store? (k : Catalog s) : Option Distinct.Store := do
  let cs ← (← tableCells? k.c.2.assembly).mapM child?
  let ps ← (← tableCells? k.p.2.assembly).mapM ForeignKeyImage.parent?
  let qs ← (← tableCells? k.q.2.assembly).mapM ForeignKeyImage.parent?
  let c ← CheckedTable.check (schema := Distinct.child) (sem := sem) cs
  let p ← CheckedTable.check (sem := sem) ps
  let q ← CheckedTable.check (sem := sem) qs
  return ⟨c, p, q⟩

structure Bound (s : Snapshot file limits) where
  catalog : Catalog s
  collected : catalog? s = some catalog
  profile : Profile
  recognized : recognize? catalog.sources = some profile
  db : Distinct.Store
  populated : store? catalog = some db

def Bound.engine (b : Bound s) := Distinct.engine b.profile.timing

/-- No caller-supplied SQL, declarations, timing or row populations. -/
def inspect? (s : Snapshot file limits) : Option (Bound s) :=
  match hc : catalog? s with
  | none => none
  | some k =>
    match ha : recognize? k.sources with
    | none => none
    | some a =>
      match hd : store? k with
      | none => none
      | some db => some ⟨k, hc, a, ha, db, hd⟩

end Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage
