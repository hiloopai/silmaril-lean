module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Incremental.Thms

/-! A fixed two-table D2 catalog. Stored keys are STRICT INTEGER. The
parent has a named rowid alias and child occurrences have distinct rowids. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites

open Silmaril.Relational.ForeignKey (Edge)

abbrev parent : TableSchema Affinity Unit where
  mode := .strict
  width := 1
  column _ := { name := "id", type := .strict .integer }
  uniqueNames := by decide
  organization := .rowid (some 0)
  generation _ := none
  suppliedExists := ⟨0, rfl⟩
  inputsSupplied := by simp
  primaryKey := some ⟨0, []⟩
  primaryKeySupplied := by simp
  organizationKey := ⟨rfl, _, rfl, rfl⟩

def fk : ForeignKey (Fin 1) := ⟨⟨0, []⟩, "p", ⟨"id", []⟩⟩

abbrev childWith (refs : List (ForeignKey (Fin 1))) : TableSchema Affinity Unit where
  mode := .strict
  width := 1
  column _ := { name := "k", type := .strict .integer }
  uniqueNames := by decide
  organization := .rowid none
  generation _ := none
  suppliedExists := ⟨0, rfl⟩
  inputsSupplied := by simp
  primaryKeySupplied := by simp
  organizationKey := trivial
  foreignKeys := refs

abbrev child := childWith [fk]

abbrev model := ValueModel.sqlValue

/-- Only used on the stored domain of these two tables. -/
def sem : TableSemantics SqlValue Affinity Unit where
  evalCheck _ _ := none
  evalGenerated _ _ := none
  keyEqual _ _ a b := decide (a = b)
  foreignEqual _ _ a b := decide (a = b)

abbrev Child := TableRow model child
abbrev Parent := TableRow model parent

def childRowWith (refs : List (ForeignKey (Fin 1))) (id : Int64) (key : Option Int64) :
    TableRow model (childWith refs) :=
  TableRow.ofCells id fun _ => match key with
    | none => ⟨.null, rfl⟩
    | some v => ⟨.integer v, rfl⟩

def childRow (id : Int64) (key : Option Int64) : Child := childRowWith [fk] id key

def parentRow (id : Int64) : Parent :=
  TableRow.ofCells id fun _ => ⟨.integer id, rfl⟩

structure Store where
  c : CheckedTable model sem child
  p : CheckedTable model sem parent

def Store.empty : Store := ⟨.empty, .empty⟩

def Store.snapshot (d : Store) : Snapshot model sem where
  tables n := if n == "c" then some ⟨child, d.c⟩ else if n == "p" then some ⟨parent, d.p⟩ else none
  objects := {}

def pairs : List (child.Index × parent.Index) := [(0, 0)]
def parentKey : Key parent.Index := ⟨0, []⟩

def rel := relation (child := child) (parent := parent) model sem pairs

def link (policy : Policy) : Edge Store :=
  edge (child := child) (parent := parent) model sem (explicit fk policy) pairs
    (fun d => d.c.rows) (fun d => d.p.rows)

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites
