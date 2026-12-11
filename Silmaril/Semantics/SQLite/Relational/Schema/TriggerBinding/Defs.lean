module

public import Silmaril.Semantics.SQLite.Relational.Schema.ViewOutput.Defs
public import Silmaril.Semantics.SQLite.Relational.Substitution.Defs

/-! Trigger declarations with a WHEN expression and ordered SELECT expr steps. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.Resolved.TriggerBinding

open SelectWhere (Expr)
open Substitution (ColumnRef)

abbrev language := ViewOutput.language Expr
abbrev Declaration := TriggerDecl (Expr ColumnRef)

variable {L : Language} {r : Relations L}

/-- Table columns or view outputs. Implicit rowid spellings are outside this scope. -/
def columnName : (t : Target r) → Fin t.width → String
  | .before i, j | .after i, j => (r.tables[i].1.column j).name
  | .insteadOf i, j => (r.views[i].output.get j).name

def lookup? (t : Target r) (name : String) : Option (Fin t.width) :=
  (List.finRange t.width).find? fun i => nameKey (columnName t i) == nameKey name

/-- Retain order, duplicates and unmatched names. Only the original empty
list denotes UPDATE without OF. A nonempty list of misses stays restricted. -/
def updateOf (t : Target r) (cols : List String) : List (String × Option (Fin t.width)) :=
  cols.map fun c => (c, lookup? t c)

/-- Syntactic overlap for a SET list of named positions, before any WHEN
condition. No claim that the assignment is legal or a row is changed. -/
def Overlap (t : Target r) (cols : List String) (assigned : List (Fin t.width)) : Prop :=
  cols = [] ∨ ∃ c ∈ cols, ∃ j ∈ assigned, lookup? t c = some j

instance (t : Target r) (cols : List String) (assigned : List (Fin t.width)) :
    Decidable (Overlap t cols assigned) := by unfold Overlap; infer_instance

def qualifier {event : TriggerEvent} : Image event → String
  | .insertNew | .updateNew => "new"
  | .deleteOld | .updateOld => "old"

def image? (event : TriggerEvent) (q : Option String) : Option (Image event) :=
  let key := q.map nameKey
  match event with
  | .insert => if key = some (nameKey "new") then some .insertNew else none
  | .delete => if key = some (nameKey "old") then some .deleteOld else none
  | .update _ =>
    if key = some (nameKey "new") then some .updateNew
    else if key = some (nameKey "old") then some .updateOld else none

def bind? (t : Target r) (event : TriggerEvent) (c : ColumnRef) : Option (TriggerRef t event) := do
  return (← image? event c.tableName, ← lookup? t c.columnName)

def expressions (d : Declaration) : List (Expr ColumnRef) := d.guard.toList ++ d.body

variable (s : Schema language) (t : Target s.relations) (name : String) (d : Declaration)

/-- Structural checks for one proposed target. UPDATE OF names are intentionally
absent from the mandatory reads. Unknown names there do not invalidate a trigger. -/
@[mk_iff]
structure Admitted : Prop where
  target : nameKey d.target = nameKey t.name
  timing : d.timing = t.timing
  allowed : reserved name = false ∧ reserved t.name = false
  fresh : nameKey name ∉ s.triggers.map (fun tr => nameKey tr.name)
  width : 0 < t.width
  distinct : (List.ofFn fun j => nameKey (columnName t j)).Nodup
  body : d.body ≠ []
  bound : ∀ e ∈ expressions d, ∀ c ∈ Generated.reads e, (bind? t d.event c).isSome

instance : Decidable (Admitted s t name d) :=
  decidable_of_iff' _ (admitted_iff s t name d)

variable {s t name d}

/-- Total substitution for Expr.mapRef. The value off the occurrence list
is immaterial by Admitted.exactRead and Admitted.independent. -/
def Admitted.rename (b : Admitted s t name d) (c : ColumnRef) : TriggerRef t d.event :=
  let first : (ev : TriggerEvent) → Image ev
    | .insert => .insertNew
    | .delete => .deleteOld
    | .update _ => .updateNew
  (bind? t d.event c).getD (first d.event, ⟨0, b.width⟩)

def Admitted.trigger (b : Admitted s t name d) : Trigger s.relations where
  name := name
  target := t
  event := d.event
  guard := d.guard.map (Expr.mapRef b.rename)
  first := (d.body.head b.body).mapRef b.rename
  rest := d.body.tail.map (Expr.mapRef b.rename)

def Admitted.schema (b : Admitted s t name d) : Schema language :=
  ⟨s.relations, b.trigger :: s.triggers⟩

def resolve? (s : Schema language) (t : Target s.relations) (name : String)
    (d : Declaration) : Option (Trigger s.relations) :=
  if b : Admitted s t name d then some b.trigger else none

end Silmaril.SQLite.Relational.Resolved.TriggerBinding
