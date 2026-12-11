module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Engine

/-! Two independently timed NO ACTION references on c(k). Both parents
have the same schema. Their rows are selected by the declared table name. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Distinct

open Silmaril.Relational.ForeignKey (Edge Edit Plan)

inductive Name where
  | p | q
  deriving DecidableEq, Repr

def Name.table : Name → String
  | .p => "p"
  | .q => "q"

def Name.parse (n : String) : Option Name :=
  if n == "p" then some .p else if n == "q" then some .q else none

def key (n : Name) : ForeignKey (Fin 1) := { fk with parentTable := n.table }

def refs := [key .p, key .q]
abbrev child := childWith refs
def cols : List (child.Index × parent.Index) := [(0, 0)]
def rel := relation (child := child) (parent := parent) model sem cols

theorem scan : Scan (C := child) (P := parent) cols :=
  exclusive_of_valid cols parentKey (by simp [cols, parentKey, Key.columns]) (.inl rfl) coherent

structure Store where
  c : CheckedTable model sem child
  p : CheckedTable model sem parent
  q : CheckedTable model sem parent

def empty : Store := ⟨.empty, .empty, .empty⟩

def Store.atParent (d : Store) : Name → CheckedTable model sem parent
  | .p => d.p
  | .q => d.q

def Store.snapshot (d : Store) : Snapshot model sem where
  tables n := if n == "c" then some ⟨child, d.c⟩ else
    (Name.parse n).map fun target => ⟨parent, d.atParent target⟩
  objects := {}

/-- Timing may vary by edge. Both UPDATE and DELETE have NO ACTION. -/
abbrev Timing := Name → Bool

def link (timing : Timing) (n : Name) : Edge Store :=
  edge (child := child) (parent := parent) model sem
    (explicit (key n) { deferred := timing n }) cols
    (fun d => d.c.rows) (fun d => (d.atParent n).rows)

inductive ParentOp where
  | insert (id : Int64)
  | change (id : Int64) (replacement : Option Int64)

inductive Op where
  | insertChild (id : Int64) (k : Option Int64)
  | changeChild (id : Int64) (replacement : Option (Option Int64))
  | parent (table : String) (op : ParentOp)

inductive Move (d : Store) where
  | child (edit : TableEdit d.c)
  | parent (n : Name) (edit : TableEdit (d.atParent n))

variable {d : Store}

def Move.after : Move d → Store
  | .child x => { d with c := x.after }
  | .parent .p x => { d with p := x.after }
  | .parent .q x => { d with q := x.after }

/-- One child edit is observed against two different parent populations.
For a parent edit the nonincident projection uses an identity edit. -/
def Move.observe (x : Move d) (n : Name) :
    Edit rel (d.c.rows, (d.atParent n).rows) (x.after.c.rows, (x.after.atParent n).rows) :=
  match x, n with
  | .child x, .p => x.child cols d.p.rows
  | .child x, .q => x.child cols d.q.rows
  | .parent .p x, .p => x.parent cols scan d.c.rows
  | .parent .q x, .q => x.parent cols scan d.c.rows
  | .parent .p _, .q => .reorder (.refl _) (.refl _)
  | .parent .q _, .p => .reorder (.refl _) (.refl _)

def Move.delta (x : Move d) (n : Name) := (x.observe n).delta

def Move.plan (timing : Timing) (x : Move d) :
    Plan d x.after [link timing .p, link timing .q] :=
  .cons _ (x.observe .p) (.cons _ (x.observe .q) .nil)

def parentEdit (d : Store) (n : Name) : ParentOp → Except Refusal (TableEdit (d.atParent n))
  | .insert id => TableEdit.insert (d.atParent n) (parentRow id)
  | .change id k => TableEdit.change (d.atParent n) id (k.map parentRow)

def generate (d : Store) : Op → Except Refusal (Move d)
  | .insertChild id k => Move.child <$> TableEdit.insert d.c (childRowWith refs id k)
  | .changeChild id k => Move.child <$> TableEdit.change d.c id (k.map (childRowWith refs id))
  | .parent name op =>
    match Name.parse name with
    | none => .error .unsupported
    | some n => Move.parent n <$> parentEdit d n op

def engine (timing : Timing) : Engine Store Op where
  edges := [link timing .p, link timing .q]
  Candidate := Move
  after x := x.after
  plan := Move.plan timing
  generate _ _ := generate

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Distinct
