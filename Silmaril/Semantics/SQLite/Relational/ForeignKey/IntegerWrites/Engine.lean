module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Comparison

/-! Shared row editing and statement execution. A physical edit can be
observed by multiple covered FKs on the same two checked tables. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites

open Silmaril.Relational.ForeignKey (Edit Plan Exclusive Edge)

inductive Refusal where
  | unsupported | localConstraint | restricted | foreignKey
  deriving DecidableEq, Repr

/-- Move one matching occurrence to the front. The permutation preserves
all other occurrences, including duplicates of the child key. -/
structure Pick {α : Type} (test : α → Bool) (rows : List α) where
  row : α
  rest : List α
  hit : test row = true
  perm : rows.Perm (row :: rest)

def pick {α : Type} (test : α → Bool) : (rows : List α) → Option (Pick test rows)
  | [] => none
  | r :: rs =>
    if h : test r then some ⟨r, rs, h, .refl _⟩
    else (pick test rs).map fun x =>
      ⟨x.row, r :: x.rest, x.hit, (x.perm.cons r).trans (.swap ..)⟩

structure Tables (C P : TableSchema Affinity Unit) where
  c : CheckedTable model sem C
  p : CheckedTable model sem P

variable {C P : TableSchema Affinity Unit}

def Scan (cols : List (C.Index × P.Index)) : Prop :=
  ∀ cs ps p, P.TableValid model sem (p :: ps) →
    Exclusive (relation (child := C) (parent := P) model sem cols) cs ps p

/-- The same endpoints and occurrence edits for every observer. A scan
certificate is needed to count the loss or repair of a parent witness. -/
structure Patch (before : Tables C P) where
  after : Tables C P
  observe : (cols : List (C.Index × P.Index)) → Scan cols →
    Edit (relation model sem cols) (before.c.rows, before.p.rows) (after.c.rows, after.p.rows)

namespace Patch

def keep (d : Tables C P) : Patch d :=
  ⟨d, fun _ _ => .reorder (.refl _) (.refl _)⟩

def seq {d : Tables C P} (x : Patch d) (y : Patch x.after) : Patch d :=
  ⟨y.after, fun k h => (x.observe k h).seq (y.observe k h)⟩

def insertChild (d : Tables C P) (c : TableRow model C) : Except Refusal (Patch d) :=
  if h : C.TableValid model sem (c :: d.c.rows) then
    .ok ⟨⟨⟨_, h⟩, d.p⟩, fun _ _ => .child d.c.rows d.p.rows c⟩
  else .error .localConstraint

def insertParent (d : Tables C P) (p : TableRow model P) : Except Refusal (Patch d) :=
  if h : P.TableValid model sem (p :: d.p.rows) then
    .ok ⟨⟨d.c, ⟨_, h⟩⟩, fun _ scan => .parent d.c.rows d.p.rows p (scan _ _ _ h)⟩
  else .error .localConstraint

def changeChild (d : Tables C P) (id : Int64) (replacement : Option (TableRow model C)) :
    Except Refusal (Patch d) := do
  let some x := pick (fun r : TableRow model C => r.rowId? == some id) d.c.rows | return .keep d
  if h : C.TableValid model sem x.rest then
    let removed : Patch d := ⟨⟨⟨_, h⟩, d.p⟩, fun _ _ =>
      .seq (.reorder x.perm (.refl d.p.rows)) (.reverse (.child x.rest d.p.rows x.row))⟩
    match replacement with
    | none => return removed
    | some c => return removed.seq (← insertChild removed.after c)
  else throw .localConstraint

/-- Apply at most one action per old child. Both profiles preserve child
rowids on assignment. The editor does not order competing rewrites. -/
def act (action : TableRow model C → Option (Effect (TableRow model C)))
    {d : Tables C P} (move : Patch d) (c : TableRow model C) : Except Refusal (Patch d) := do
  let some id := c.rowId? | throw .unsupported
  let some effect := action c | throw .restricted
  match effect with
  | .keep => return move
  | .delete => return move.seq (← changeChild move.after id none)
  | .assign row => return move.seq (← changeChild move.after id (some row))

def changeParent (d : Tables C P) (id : Int64) (replacement : Option (TableRow model P))
    (action : TableRow model P → TableRow model C → Option (Effect (TableRow model C))) :
    Except Refusal (Patch d) := do
  let some x := pick (fun r : TableRow model P => r.rowId? == some id) d.p.rows | return .keep d
  if h : P.TableValid model sem x.rest ∧ P.TableValid model sem (x.row :: x.rest) then
    let removed : Patch d := ⟨⟨d.c, ⟨_, h.1⟩⟩, fun _ scan =>
      .seq (.reorder (.refl d.c.rows) x.perm)
        (.reverse (.parent d.c.rows x.rest x.row (scan _ _ _ h.2)))⟩
    let moved ← match replacement with
      | none => pure removed
      | some p => removed.seq <$> insertParent removed.after p
    d.c.rows.foldlM (act (action x.row)) moved
  else throw .localConstraint

end Patch

/-- A generator returns the same candidate for every edge. The shared
executor gates the complete list of events exactly once. -/
structure Engine (DB Command : Type) where
  edges : List (Edge DB)
  Candidate : DB → Type
  after : {d : DB} → Candidate d → DB
  plan : {d : DB} → (x : Candidate d) → Plan d (after x) edges
  generate : Bool → Bool → (d : DB) → Command → Except Refusal (Candidate d)

namespace Engine

variable {DB Command : Type} (e : Engine DB Command)

def editor (enabled force : Bool) (d : DB) (op : Command) : Option (DB × List Command) :=
  (e.generate enabled force d op).toOption.map fun x => (e.after x, [])

def write (s : Connection DB) (op : Command) : Except Refusal (Connection DB) := do
  let x ← e.generate s.enabled s.force s.current.db op
  let some t := s.statement (e.after x) (e.plan x).events | throw .foreignKey
  return t

def writeAll (s : Connection DB) (ops : List Command) : Except Refusal (Connection DB) :=
  ops.foldlM e.write s

end Engine
end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites
