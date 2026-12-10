module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Thms

/-! Two overlapping explicit FKs backed by one UNIQUE (a,b) key.
The reversed edge can act. The forward edge observes the same writes. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite

def key : Key (Fin 2) := ⟨0, [1]⟩

def fk (rev : Bool) : ForeignKey (Fin 2) :=
  ⟨key, "p", if rev then ⟨"b", ["a"]⟩ else ⟨"a", ["b"]⟩⟩

abbrev schema (isParent : Bool) : TableSchema Affinity Unit where
  mode := .strict
  width := 2
  column i := {
    name := if isParent then (if i = 0 then "a" else "b") else (if i = 0 then "x" else "y")
    type := .strict .integer }
  uniqueNames := by cases isParent <;> decide
  organization := .rowid none
  generation _ := none
  suppliedExists := ⟨0, rfl⟩
  inputsSupplied := by simp
  primaryKeySupplied := by simp
  organizationKey := trivial
  uniqueKeys := if isParent then [key] else []
  foreignKeys := if isParent then [] else [fk true, fk false]

abbrev child := schema false
abbrev parent := schema true
abbrev Store := Tables child parent
abbrev Tuple := Option Int64 × Option Int64

def row (isParent : Bool) (id : Int64) (k : Tuple) : TableRow model (schema isParent) :=
  TableRow.ofCells id fun i => match if i.val = 0 then k.1 else k.2 with
    | none => ⟨.null, rfl⟩
    | some v => ⟨.integer v, rfl⟩

def values {isParent : Bool} (r : TableRow model (schema isParent)) : Tuple :=
  (model.asRowId (r.get 0), model.asRowId (r.get 1))

def empty : Store := ⟨.empty, .empty⟩

def snapshot (d : Store) : Snapshot model sem where
  tables n := if n == "c" then some ⟨child, d.c⟩ else if n == "p" then some ⟨parent, d.p⟩ else none
  objects := {}

def pairs (rev : Bool) : List (child.Index × parent.Index) :=
  if rev then [(0, 1), (1, 0)] else [(0, 0), (1, 1)]

def rel (rev : Bool) := relation (child := child) (parent := parent) model sem (pairs rev)

structure Config where
  active : Policy := {}
  passive : Policy := {}
  defaultKey : Tuple := (none, none)

def link (cfg : Config) (rev : Bool) : Silmaril.Relational.ForeignKey.Edge Store :=
  edge (child := child) (parent := parent) model sem
    (explicit (fk rev) (if rev then cfg.active else cfg.passive)) (pairs rev)
    (fun d => d.c.rows) (fun d => d.p.rows)

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite
