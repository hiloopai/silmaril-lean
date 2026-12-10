module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Engine

/-! Single-row writes on the fixed integer catalog. Operations address
rows by rowid. A successful candidate includes an edit of the actual two
projections, before either statement or transaction gates are applied. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites

open Silmaril.Relational.ForeignKey (Edit Plan)

structure Config where
  policy : Policy := {}
  defaultKey : Option Int64 := none

/-- Inputs are stored values. Automatic rowid allocation and SQL write
coercions are outside this slice. -/
inductive Op where
  | insertChild (id : Int64) (key : SqlValue)
  | updateChild (id : Int64) (key : SqlValue)
  | deleteChild (id : Int64)
  | insertParent (key : SqlValue)
  | updateParent (id : Int64) (key : SqlValue)
  | deleteParent (id : Int64)

def parentInput : SqlValue → Except Refusal Int64
  | .integer i => .ok i
  | _ => .error .unsupported

def childInput : SqlValue → Except Refusal (Option Int64)
  | .null => .ok none
  | x => some <$> parentInput x

structure Move (before : Store) where
  after : Store
  edit : Edit rel (before.c.rows, before.p.rows) (after.c.rows, after.p.rows)

def Move.keep (d : Store) : Move d :=
  ⟨d, .reorder (.refl _) (.refl _)⟩

def Move.seq {d : Store} (x : Move d) (y : Move x.after) : Move d :=
  ⟨y.after, x.edit.seq y.edit⟩

def Move.plan {d : Store} (x : Move d) (cfg : Config) : Plan d x.after [link cfg.policy] :=
  .cons (link cfg.policy) x.edit .nil

def Store.tables (d : Store) : Tables child parent := ⟨d.c, d.p⟩

def Move.ofPatch {d : Store} (x : Patch d.tables) : Move d :=
  ⟨⟨x.after.c, x.after.p⟩, x.observe pairs exclusive⟩

def insertChild (d : Store) (id : Int64) (k : Option Int64) : Except Refusal (Move d) :=
  Move.ofPatch <$> Patch.insertChild d.tables (childRow id k)

def insertParent (d : Store) (id : Int64) : Except Refusal (Move d) :=
  Move.ofPatch <$> Patch.insertParent d.tables (parentRow id)

def changeChild (d : Store) (id : Int64) (replacement : Option (Option Int64)) :
    Except Refusal (Move d) :=
  Move.ofPatch <$> Patch.changeChild d.tables id (replacement.map (childRow id))

def action (cfg : Config) (enabled force : Bool) (replacement : Option Int64)
    (old : Parent) (c : Child) : Option (Effect Child) :=
  actionFor rel cfg.policy enabled force c old (replacement.map fun k => childRow c.rowId (some k))
    true (childRow c.rowId none) (childRow c.rowId cfg.defaultKey)

def act (cfg : Config) (enabled force : Bool) (old : Parent) (replacement : Option Int64)
    {d : Store} (move : Move d) (c : Child) : Except Refusal (Move d) := do
  let x ← Patch.act (action cfg enabled force replacement old) (.keep move.after.tables) c
  return move.seq (Move.ofPatch x)

def changeParent (cfg : Config) (enabled force : Bool) (d : Store) (id : Int64)
    (replacement : Option Int64) : Except Refusal (Move d) :=
  if replacement == some id then .ok (.keep d)
  else Move.ofPatch <$> Patch.changeParent d.tables id (replacement.map parentRow)
    (action cfg enabled force replacement)

def generate (cfg : Config) (enabled force : Bool) (d : Store) (op : Op) :
    Except Refusal (Move d) := do
  match op with
  | .insertChild id v => insertChild d id (← childInput v)
  | .updateChild id v => changeChild d id (some (← childInput v))
  | .deleteChild id => changeChild d id none
  | .insertParent v => insertParent d (← parentInput v)
  | .updateParent id v => changeParent cfg enabled force d id (some (← parentInput v))
  | .deleteParent id => changeParent cfg enabled force d id none

def engine (cfg : Config) : Engine Store Op where
  edges := [link cfg.policy]
  Candidate := Move
  after x := x.after
  plan x := x.plan cfg
  generate := generate cfg

def editor (cfg : Config) (enabled force : Bool) (d : Store) (op : Op) :
    Option (Store × List Op) :=
  (engine cfg).editor enabled force d op

def write (cfg : Config) (s : Connection Store) (op : Op) : Except Refusal (Connection Store) :=
  (engine cfg).write s op

def writeAll (cfg : Config) (s : Connection Store) (ops : List Op) :
    Except Refusal (Connection Store) :=
  (engine cfg).writeAll s ops

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites
