module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Comparison

/-! One parent change can affect both references to the same child tuple.
Only the reversed FK may rewrite it. Reject competing action policies. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite

open Silmaril.Relational.ForeignKey (Plan)

inductive Op where
  | insertChild (id : Int64) (k : Tuple)
  | insertParent (id : Int64) (k : Tuple)
  | changeChild (id : Int64) (replacement : Option Tuple)
  | changeParent (id : Int64) (replacement : Option Tuple)

/-- Assignment on UPDATE CASCADE copies (b, a) in child FK order. A
constant default is already in child order. None means DELETE. -/
def action (cfg : Config) (enabled force : Bool) (replacement : Option Tuple)
    (old : TableRow model parent) (c : TableRow model child) :
    Option (Effect (TableRow model child)) :=
  let assign := row false c.rowId
  actionFor (rel true) cfg.active enabled force c old
    (replacement.map fun k => assign k.swap) (replacement != some (values old))
    (assign (none, none)) (assign cfg.defaultKey)

def supported (cfg : Config) : Bool :=
  cfg.passive.onDelete == .noAction && cfg.passive.onUpdate == .noAction

def generate (cfg : Config) (enabled force : Bool) (d : Store) (op : Op) :
    Except Refusal (Patch d) :=
  if !supported cfg then .error .unsupported else
    match op with
    | .insertChild i k => Patch.insertChild d (row false i k)
    | .insertParent i k => Patch.insertParent d (row true i k)
    | .changeChild i k => Patch.changeChild d i (k.map (row false i))
    | .changeParent i k => Patch.changeParent d i (k.map (row true i)) (action cfg enabled force k)

def plan (cfg : Config) {d : Store} (x : Patch d) :
    Plan d x.after [link cfg true, link cfg false] :=
  .cons _ (x.observe (pairs true) (scan true))
    (.cons _ (x.observe (pairs false) (scan false)) .nil)

def engine (cfg : Config) : Engine Store Op where
  edges := [link cfg true, link cfg false]
  Candidate := Patch
  after x := x.after
  plan := plan cfg
  generate := generate cfg

def delta (rev : Bool) {d : Store} (x : Patch d) : Int :=
  (x.observe (pairs rev) (scan rev)).delta

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite
