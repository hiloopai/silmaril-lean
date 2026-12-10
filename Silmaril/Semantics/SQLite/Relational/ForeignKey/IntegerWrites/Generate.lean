module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Comparison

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

inductive Refusal where
  | unsupported | localConstraint | restricted | foreignKey
  deriving DecidableEq, Repr

def parentInput : SqlValue → Except Refusal Int64
  | .integer i => .ok i
  | _ => .error .unsupported

def childInput : SqlValue → Except Refusal (Option Int64)
  | .null => .ok none
  | x => some <$> parentInput x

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

structure Move (before : Store) where
  after : Store
  edit : Edit rel (before.c.rows, before.p.rows) (after.c.rows, after.p.rows)

def Move.keep (d : Store) : Move d :=
  ⟨d, .reorder (.refl _) (.refl _)⟩

def Move.seq {d : Store} (x : Move d) (y : Move x.after) : Move d :=
  ⟨y.after, x.edit.seq y.edit⟩

def Move.plan {d : Store} (x : Move d) (cfg : Config) : Plan d x.after [link cfg.policy] :=
  .cons (link cfg.policy) x.edit .nil

def insertChild (d : Store) (id : Int64) (k : Option Int64) : Except Refusal (Move d) :=
  let c := childRow id k
  if h : child.TableValid model sem (c :: d.c.rows) then
    .ok ⟨⟨⟨_, h⟩, d.p⟩, .child d.c.rows d.p.rows c⟩
  else .error .localConstraint

def insertParent (d : Store) (id : Int64) : Except Refusal (Move d) :=
  let p := parentRow id
  if h : parent.TableValid model sem (p :: d.p.rows) then
    .ok ⟨⟨d.c, ⟨_, h⟩⟩, .parent d.c.rows d.p.rows p (exclusive _ _ _ h)⟩
  else .error .localConstraint

/-- None deletes the child. A replacement may itself be SQL NULL. -/
def changeChild (d : Store) (id : Int64) (replacement : Option (Option Int64)) :
    Except Refusal (Move d) := do
  let some x := pick (fun r : Child => r.rowId? == some id) d.c.rows | return .keep d
  if h : child.TableValid model sem x.rest then
    let removed : Move d := ⟨⟨⟨_, h⟩, d.p⟩,
      .seq (.reorder x.perm (.refl d.p.rows)) (.reverse (.child x.rest d.p.rows x.row))⟩
    match replacement with
    | none => return removed
    | some k => return removed.seq (← insertChild removed.after id k)
  else throw .localConstraint

/-- Visit the pre-statement children once. The two tables are distinct
and the child has no inbound edges or triggers. -/
def act (cfg : Config) (enabled force : Bool) (old : Parent) (replacement : Option Int64)
    {d : Store} (move : Move d) (c : Child) : Except Refusal (Move d) := do
  let some effect := actionFor rel cfg.policy enabled force c old (replacement.map some)
    true none cfg.defaultKey | throw .restricted
  match effect with
  | .keep => return move
  | .delete => return move.seq (← changeChild move.after c.rowId none)
  | .assign k => return move.seq (← changeChild move.after c.rowId (some k))

def changeParent (cfg : Config) (enabled force : Bool) (d : Store) (id : Int64)
    (replacement : Option Int64) : Except Refusal (Move d) := do
  if replacement == some id then return .keep d
  let some x := pick (fun r : Parent => r.rowId? == some id) d.p.rows | return .keep d
  if h : parent.TableValid model sem x.rest ∧ parent.TableValid model sem (x.row :: x.rest) then
    let removed : Move d := ⟨⟨d.c, ⟨_, h.1⟩⟩, .seq (.reorder (.refl d.c.rows) x.perm)
      (.reverse (.parent d.c.rows x.rest x.row (exclusive _ _ _ h.2)))⟩
    let moved ← match replacement with
      | none => pure removed
      | some k => removed.seq <$> insertParent removed.after k
    d.c.rows.foldlM (act cfg enabled force x.row replacement) moved
  else throw .localConstraint

def generate (cfg : Config) (enabled force : Bool) (d : Store) (op : Op) :
    Except Refusal (Move d) := do
  match op with
  | .insertChild id v => insertChild d id (← childInput v)
  | .updateChild id v => changeChild d id (some (← childInput v))
  | .deleteChild id => changeChild d id none
  | .insertParent v => insertParent d (← parentInput v)
  | .updateParent id v => changeParent cfg enabled force d id (some (← parentInput v))
  | .deleteParent id => changeParent cfg enabled force d id none

/-- The action writes are already included in the returned move. -/
def editor (cfg : Config) (enabled force : Bool) (d : Store) (op : Op) :
    Option (Store × List Op) :=
  (generate cfg enabled force d op).toOption.map fun x => (x.after, [])

/-- A failed write has no successor. Keep the input connection for retry. -/
def write (cfg : Config) (s : Connection Store) (op : Op) : Except Refusal (Connection Store) := do
  let x ← generate cfg s.enabled s.force s.current.db op
  let some t := s.statement x.after (x.plan cfg).events | throw .foreignKey
  return t

/-- Consecutive successful statements, with no transaction-control or
PRAGMA changes interleaved. -/
def writeAll (cfg : Config) (s : Connection Store) (ops : List Op) :
    Except Refusal (Connection Store) :=
  ops.foldlM (write cfg) s

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites
