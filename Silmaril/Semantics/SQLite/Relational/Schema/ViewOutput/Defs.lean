module

public import Silmaril.Semantics.SQLite.Relational.Schema.Generated.Defs

/-! Single-source views over the existing positional SELECT-WHERE AST. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.Resolved.ViewOutput

/-- The ordered source names give meaning to *all* positions in SELECT and WHERE. -/
structure Query where
  source : String
  scope : List String
  select : SelectWhere.Select1 scope.length

def Query.arity (q : Query) : Nat := q.select.projection.length

def language (step : Type → Type) : Language := Generated.language Query.arity step

/-- In this profile an empty D2 column list means no CREATE VIEW name list.
The SELECT labels have already been resolved. -/
def names (d : ViewDecl Query) : List String :=
  if d.columns.isEmpty then d.definition.select.labels else d.columns

variable {step : Type → Type} (r : Relations (language step)) (i : Fin r.tables.length)
  (name : String) (d : ViewDecl Query)

/-- One new view in one database. Uniqueness of the source itself requires
a well-formed input schema. Names are decoded and NUL-free. -/
@[mk_iff]
structure Admitted : Prop where
  source : nameKey d.definition.source = nameKey r.tables[i].1.name
  scope : d.definition.scope.map nameKey = List.ofFn (fun j => nameKey (r.tables[i].1.column j).name)
  allowed : reserved name = false
  fresh : nameKey name ∉ nameKey "sqlite_schema" :: nameKey "sqlite_master" ::
    r.entries.map (fun e => nameKey e.name)
  labels : d.definition.select.labels.length = d.definition.arity
  width : (names d).length = d.definition.arity
  nonempty : names d ≠ []
  distinct : ((names d).map nameKey).Nodup
  stable : ∀ k ∈ (names d).map nameKey, k ≠ nameKey "true" ∧ k ≠ nameKey "false"

instance : Decidable (Admitted r i name d) :=
  decidable_of_iff' _ (admitted_iff r i name d)

variable {r i name d}

theorem Admitted.scopeWidth (b : Admitted r i name d) :
    d.definition.scope.length = r.tables[i].1.width := by
  simpa using congrArg List.length b.scope

/-- Direct column affinity. Ordinary ANY and STRICT ANY differ. -/
def affinity {m : TypingMode} : DeclaredColumnType Affinity m → Affinity
  | .dynamic _ a => a
  | .dynamicAny => .numeric
  | .strict t => t.affinity

/-- Rowid aliases resolve to the integer key. Other declared columns
inherit their effective collation. No scalar constructor here is a CAST
or an explicit COLLATE. -/
def column {L : Language} (t : Table L) {n : Nat} (w : n = t.width) (label : String) :
    SelectWhere.Expr (Fin n) → OutputColumn
  | .col ref =>
    let j := Fin.cast w ref
    let coll := match t.layout with
      | .alias pk _ => if pk = j then "binary" else t.collation j
      | _ => t.collation j
    ⟨label, .known (affinity (t.column j).type), some coll⟩
  | .lit _ | .eq .. | .not _ | .and .. | .or .. | .typeof1 _ | .length1 _ | .ifnull2 .. =>
    ⟨label, .absent, none⟩

def Admitted.view (b : Admitted r i name d) : View (language step) where
  name := name
  query := d.definition
  naming := if d.columns.isEmpty then .inferred else .declared
  output := List.ofFn fun j : Fin (names d).length =>
    column r.tables[i].1 b.scopeWidth ((names d).get j)
      (d.definition.select.projection.get (Fin.cast b.width j))

/-- Extend just the relation list. No trigger is rewritten. -/
def Admitted.relations (b : Admitted r i name d) : Relations (language step) :=
  { r with views := r.views ++ [b.view] }

/-- The view's position after appending it, for INSTEAD OF triggers. -/
def Admitted.target (b : Admitted r i name d) : Target b.relations :=
  .insteadOf ⟨r.views.length, by simp [relations]⟩

/-- Recover this profile's D2 declaration, keeping SELECT labels separate
from an explicit CREATE VIEW name list. -/
def toDecl (v : View (language step)) : ViewDecl Query :=
  ⟨match v.naming with
   | .inferred => []
   | .declared => v.output.map OutputColumn.name,
   v.query⟩

/-- Check an explicitly proposed source position. Keep the declaration
and original SQL separately even when this profile declines it. -/
def resolve? (r : Relations (language step)) (i : Fin r.tables.length)
    (name : String) (d : ViewDecl Query) : Option (View (language step)) :=
  if b : Admitted r i name d then some b.view else none

end Silmaril.SQLite.Relational.Resolved.ViewOutput
