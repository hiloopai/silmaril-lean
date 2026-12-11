module

public import Silmaril.Formats.Sqlite.Schema.ForeignKeyImage.Defs
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Report
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Defs

/-! One explicit composite FK, two exact catalog spellings. The composite
fixture supplies the row types and two possible key relations. Only the
relation named in the stored CREATE is checked. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage

open Integrity (Cell SchemaRow Scalar)
open Integrity.WholeImage (Snapshot tableCells? indexData?)
open ForeignKeyImage (Object Named)
open Silmaril.SQLite.Relational Silmaril.SQLite.Relational.ForeignKey IntegerWrites

def parentSQL := "CREATE TABLE p(a INTEGER, b INTEGER, UNIQUE(a,b)) STRICT"

def childSQL (rev : Bool) :=
  "CREATE TABLE c(x INTEGER, y INTEGER, FOREIGN KEY(x,y) REFERENCES p(" ++
    (if rev then "b,a" else "a,b") ++ ")) STRICT"

def autoindex : Integrity.IndexDef := ⟨"sqlite_autoindex_p_1", "p", [0, 1], true⟩

def sources (rev : Bool) : Resolved.ForeignKeySource.Sources :=
  [("c", some (childSQL rev)), ("p", some parentSQL), (autoindex.name, none)]

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}

/-- Keep the automatic index's SQL NULL and its owning table. The forest
also ties the decoded root number to the attached assembly. -/
def indexFields (root : Nat) : List (Option Value) :=
  [some (.text "index"), some (.text autoindex.name), some (.text autoindex.table),
   some (.integer (Int64.ofNat root)), some .null]

structure Catalog (s : Snapshot file limits) where
  rev : Bool
  c : Object s
  p : Object s
  idx : Object s
  child : Named c "c" (childSQL rev)
  parent : Named p "p" parentSQL
  index : idx.1.fields = indexFields idx.2.assembly.root ∧ idx.2.assembly.family = .index
  distinct : [c.2.assembly.root, p.2.assembly.root, idx.2.assembly.root].Nodup
  complete : s.forest.objects.Perm [c, p, idx]

/-- Unlike a text-only schema row, an automatic index has NULL SQL. -/
def source? (cell : Cell) : Option (String × Option String) :=
  match SchemaRow.ofRecord? cell.record with
  | some r => some (r.name, some r.sql)
  | none => match cell.fields with
    | [some (.text "index"), some (.text n), some (.text _), some (.integer _), some .null] =>
      some (n, none)
    | _ => none

def catalog? (s : Snapshot file limits) : Option (Catalog s) := do
  guard (s.forest.objects.length == 3)
  let name := fun cell => ((source? cell).map Prod.fst).getD ""
  let le := fun x y : Object s => decide (name x.1 ≤ name y.1)
  match h : s.forest.objects.mergeSort le with
  | [c, p, idx] => do
    let r ← SchemaRow.ofRecord? c.1.record
    let rev := r.sql == childSQL true
    if ok : Named c "c" (childSQL rev) ∧ Named p "p" parentSQL ∧
        (idx.1.fields = indexFields idx.2.assembly.root ∧ idx.2.assembly.family = .index) ∧
        [c.2.assembly.root, p.2.assembly.root, idx.2.assembly.root].Nodup then
      some ⟨rev, c, p, idx, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2, h ▸ (List.mergeSort_perm _ le).symm⟩
    else none
  | _ => none

def integer? : Value → Option (Option Int64)
  | .null => some none
  | .integer i => some (some i)
  | _ => none

def row? (isParent : Bool) (cell : Cell) : Option (TableRow model (Composite.schema isParent)) := do
  let id ← cell.rowid
  let [some x, some y] := cell.fields | none
  return Composite.row isParent id (← integer? x, ← integer? y)

def store? (k : Catalog s) : Option Composite.Store := do
  let cs ← (← tableCells? k.c.2.assembly).mapM (row? false)
  let ps ← (← tableCells? k.p.2.assembly).mapM (row? true)
  let c ← CheckedTable.check (sem := sem) cs
  let p ← CheckedTable.check (sem := sem) ps
  return ⟨c, p⟩

def scalar : Option Int64 → Scalar
  | none => ⊥
  | some n => n.toInt

/-- Always physical (a,b,rowid), independent of the REFERENCES order. -/
def entry (k : Composite.Tuple) (id : Int64) : Integrity.Key :=
  [scalar k.1, scalar k.2, (id.toInt : Scalar)]

def parentEntry (r : TableRow model Composite.parent) : Integrity.Key :=
  entry (Composite.values r) r.rowId

def indexOrder (rev : Bool) (child : Composite.Tuple) : Composite.Tuple :=
  if rev then child.swap else child

structure Bound (s : Snapshot file limits) where
  catalog : Catalog s
  collected : catalog? s = some catalog
  db : Composite.Store
  populated : store? catalog = some db
  index : Integrity.Report.IndexData
  projected : indexData? catalog.idx.2.assembly autoindex = some index
  ordered : index.entries.Pairwise (· < ·)
  exact : index.entries.Perm (db.p.rows.map parentEntry)

def inspect? (s : Snapshot file limits) : Option (Bound s) :=
  match hc : catalog? s with
  | none => none
  | some k =>
    match hd : store? k with
    | none => none
    | some db =>
      match hi : indexData? k.idx.2.assembly autoindex with
      | none => none
      | some i =>
        if h : i.entries.Pairwise (· < ·) ∧ i.entries.Perm (db.p.rows.map parentEntry) then
          some ⟨k, hc, db, hd, i, hi, h.1, h.2⟩
        else none

def childId (c : TableRow model Composite.child) : Int64 := c.rowId

/-- Read-only check of the sole FK. Admission and satisfaction are separate. -/
def Bound.violations (b : Bound s) : List Int64 :=
  ((Composite.rel b.catalog.rev).violations b.db.c.rows b.db.p.rows).map childId

end Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage
