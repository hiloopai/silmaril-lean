module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Comparison

/-! Shared row editing and statement execution. A physical edit can be
observed by multiple covered FKs on the same two checked tables. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites

open Silmaril.Relational.ForeignKey (Edit Plan Exclusive Edge)

inductive Refusal where
  | unsupported | localConstraint | restricted | foreignKey | depthLimit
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

/-- One local table edit. Observe the *same* physical edit against any
unchanged opposite projection. A parent observation needs a scan proof. -/
structure TableEdit {T : TableSchema Affinity Unit} (before : CheckedTable model sem T) where
  after : CheckedTable model sem T
  child : {P : TableSchema Affinity Unit} → (cols : List (T.Index × P.Index)) →
    (ps : List (TableRow model P)) → Edit (relation model sem cols) (before.rows, ps) (after.rows, ps)
  parent : {C : TableSchema Affinity Unit} → (cols : List (C.Index × T.Index)) → Scan cols →
    (cs : List (TableRow model C)) → Edit (relation model sem cols) (cs, before.rows) (cs, after.rows)

namespace TableEdit

variable {T : TableSchema Affinity Unit}

def keep (d : CheckedTable model sem T) : TableEdit d :=
  ⟨d, fun _ _ => .reorder (.refl _) (.refl _), fun _ _ _ => .reorder (.refl _) (.refl _)⟩

def seq {d : CheckedTable model sem T} (x : TableEdit d) (y : TableEdit x.after) : TableEdit d :=
  ⟨y.after, fun k ps => (x.child k ps).seq (y.child k ps),
    fun k h cs => (x.parent k h cs).seq (y.parent k h cs)⟩

def insert (d : CheckedTable model sem T) (r : TableRow model T) : Except Refusal (TableEdit d) :=
  if h : T.TableValid model sem (r :: d.rows) then
    .ok ⟨⟨_, h⟩, fun _ ps => .child d.rows ps r,
      fun _ scan cs => .parent cs d.rows r (scan _ _ _ h)⟩
  else .error .localConstraint

/-- Removing a single occurrence preserves local validity. The original
checked row and its permutation supply the parent scan certificate. -/
def erase (d : CheckedTable model sem T) {test : TableRow model T → Bool}
    (x : Pick test d.rows) : TableEdit d :=
  let h := perm_valid T d.2 x.perm
  ⟨⟨x.rest, ⟨fun r m => h.1 r (.tail _ m), (List.pairwise_cons.mp h.2).2⟩⟩,
    fun _ ps => .seq (.reorder x.perm (.refl ps)) (.reverse (.child x.rest ps x.row)),
    fun _ scan cs => .seq (.reorder (.refl cs) x.perm)
      (.reverse (.parent cs x.rest x.row (scan _ _ _ h)))⟩

def replace (d : CheckedTable model sem T) {test : TableRow model T → Bool}
    (x : Pick test d.rows) (replacement : Option (TableRow model T)) :
    Except Refusal (TableEdit d) := do
  let removed := erase d x
  match replacement with
  | none => return removed
  | some r => return removed.seq (← insert removed.after r)

/-- Delete matching occurrences. Each recursive call has one fewer row.
The number of siblings is independent of the FK action depth. -/
def eraseWhere (d : CheckedTable model sem T) (test : TableRow model T → Bool) : TableEdit d :=
  match pick test d.rows with
  | none => .keep d
  | some x =>
    let removed := erase d x
    removed.seq (eraseWhere removed.after test)
termination_by d.rows.length
decreasing_by
  change x.rest.length < d.rows.length
  rw [x.perm.length_eq]
  exact Nat.lt_succ_self _

def change (d : CheckedTable model sem T) (id : Int64) (replacement : Option (TableRow model T)) :
    Except Refusal (TableEdit d) := do
  let some x := pick (fun r : TableRow model T => r.rowId? == some id) d.rows | return .keep d
  replace d x replacement

end TableEdit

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

def ofChild (d : Tables C P) (x : TableEdit d.c) : Patch d :=
  ⟨⟨x.after, d.p⟩, fun k _ => x.child k d.p.rows⟩

def ofParent (d : Tables C P) (x : TableEdit d.p) : Patch d :=
  ⟨⟨d.c, x.after⟩, fun k h => x.parent k h d.c.rows⟩

def insertChild (d : Tables C P) (c : TableRow model C) : Except Refusal (Patch d) :=
  ofChild d <$> TableEdit.insert d.c c

def insertParent (d : Tables C P) (p : TableRow model P) : Except Refusal (Patch d) :=
  ofParent d <$> TableEdit.insert d.p p

def changeChild (d : Tables C P) (id : Int64) (replacement : Option (TableRow model C)) :
    Except Refusal (Patch d) :=
  ofChild d <$> TableEdit.change d.c id replacement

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
  let moved ← TableEdit.replace d.p x replacement
  d.c.rows.foldlM (act (action x.row)) (ofParent d moved)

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
