module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Engine

/-! A root DELETE on p(id), with m(id) referencing p(id) and l(k)
referencing m(id). Both declarations are immediate ON DELETE CASCADE.
The middle column is itself a named INTEGER PRIMARY KEY. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Cascade

open Silmaril.Relational.ForeignKey (Relation Edge Plan)

abbrev middle : TableSchema Affinity Unit := { parent with foreignKeys := [fk] }
def leafKey : ForeignKey (Fin 1) := { fk with parentTable := "m" }
abbrev leaf := childWith [leafKey]

structure Store where
  p : CheckedTable model sem parent
  m : CheckedTable model sem middle
  l : CheckedTable model sem leaf

def Store.snapshot (d : Store) : Snapshot model sem where
  tables n := if n == "p" then some ⟨parent, d.p⟩
    else if n == "m" then some ⟨middle, d.m⟩
    else if n == "l" then some ⟨leaf, d.l⟩ else none
  objects := {}

def upper : Edge Store :=
  edge (child := middle) (parent := parent) model sem (explicit fk { onDelete := .cascade })
    [(0, 0)] (fun d => d.m.rows) (fun d => d.p.rows)

def lower : Edge Store :=
  edge (child := leaf) (parent := middle) model sem (explicit leafKey { onDelete := .cascade })
    [(0, 0)] (fun d => d.l.rows) (fun d => d.m.rows)

theorem upper_scan : Scan (C := middle) (P := parent) [(0, 0)] :=
  exclusive_of_valid _ parentKey (by simp [parentKey, Key.columns]) (.inl rfl) coherent

theorem lower_scan : Scan (C := leaf) (P := middle) [(0, 0)] :=
  exclusive_of_valid _ parentKey (by simp [parentKey, Key.columns]) (.inl rfl)
    (coherentKey middle parentKey)

/-- Propagate a deleted parent population through one CASCADE edge.
Use old rows so removing a parent does not lose the action key. -/
def induced {C P K : Type} (r : Relation C P K) (ps : List P) (cut : P → Bool) (c : C) : Bool :=
  ps.any fun p => cut p && r.references c p

def rootCut (id : Int64) (r : Parent) : Bool := r.rowId? == some id

def middleCut (d : Store) (enabled : Bool) (id : Int64) (m : TableRow model middle) : Bool :=
  enabled && induced upper.relation d.p.rows (rootCut id) m

def leafCut (d : Store) (enabled : Bool) (id : Int64) : TableRow model leaf → Bool :=
  induced lower.relation d.m.rows (middleCut d enabled id)

/-- All and only the survivors, with multiplicity. No sibling order is required. -/
def Exact (d : Store) (enabled : Bool) (id : Int64) (after : Store) : Prop :=
  after.p.rows.Perm (d.p.rows.filter fun r => !rootCut id r) ∧
  after.m.rows.Perm (d.m.rows.filter fun r => !middleCut d enabled id r) ∧
  after.l.rows.Perm (d.l.rows.filter fun r => !leafCut d enabled id r)

structure Schedule (d : Store) where
  root : TableEdit d.p
  mid : TableEdit d.m
  leaves : TableEdit d.l

def schedule (d : Store) (enabled : Bool) (id : Int64) : Schedule d :=
  ⟨TableEdit.eraseWhere d.p (rootCut id),
    TableEdit.eraseWhere d.m (middleCut d enabled id),
    TableEdit.eraseWhere d.l (leafCut d enabled id)⟩

variable {d : Store}

def Schedule.after (x : Schedule d) : Store := ⟨x.root.after, x.mid.after, x.leaves.after⟩

/-- Root, middle, leaves. Observe the same middle edit as a child on
the first edge and as a parent on the second. Gate the whole statement. -/
def Schedule.plan (x : Schedule d) : Plan d x.after [upper, lower] :=
  .cons upper ((x.root.parent [(0, 0)] upper_scan d.m.rows).seq
    (x.mid.child [(0, 0)] x.root.after.rows))
  (.cons lower ((x.mid.parent [(0, 0)] lower_scan d.l.rows).seq
    (x.leaves.child [(0, 0)] x.mid.after.rows)) .nil)

/-- Freshly prepared statement. The pinned build checks trigger-program
nesting even when no row meets the WHERE clause. -/
def engine (depth : Nat) : Engine Store Int64 where
  edges := [upper, lower]
  Candidate := Schedule
  after := Schedule.after
  plan := Schedule.plan
  generate enabled _ d id :=
    if enabled && depth < 2 then .error .depthLimit else .ok (schedule d enabled id)

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Cascade
