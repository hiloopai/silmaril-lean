module
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Defs
public import Silmaril.Formats.Lemon.Table.Construction.Witness.Defs

namespace Silmaril.Formats.Lemon.Table.Runtime.Normalization.Discovery

open Silmaril.Formats.Lemon.Table.Construction (Witness)

@[expose] public section

/-- Lemon scans the sorted closure and first explores each whole slot at
its earliest item. A compound terminal contributes a single target here. -/
def targets (grammar : Grammar) (lr : Witness) (state : Nat) : Option (List Nat) := do
  let row ← lr.rowAt state
  let slots := ((row.items lr).filterMap (·.next grammar)).eraseDups
  slots.mapM (fun slot => row.edges.lookup slot)

structure Cursor where
  next : Nat
  pending : List Nat
  deriving Repr

def start (lr : Witness) : Cursor := ⟨0, [lr.initial]⟩

def finish (lr : Witness) : Cursor := ⟨lr.rowCount, []⟩

def originalIndex (order original : StateOrder) (state : Nat) : Option Nat :=
  order.toRuntime[state]?.bind (fun runtime => original.toSource[runtime]?)

/-- A depth-first visit checks the discovery position of each newly
allocated state. Earlier ranks are the already visited prefix. -/
def step (grammar : Grammar) (lr : Witness) (order original : StateOrder)
    (cursor : Cursor) : Option Cursor := do
  let state :: pending := cursor.pending | none
  let rank ← originalIndex order original state
  if rank < cursor.next then
    return ⟨cursor.next, pending⟩
  else if rank = cursor.next then
    return ⟨cursor.next + 1, (← targets grammar lr state) ++ pending⟩
  else none

def run (grammar : Grammar) (lr : Witness) (order original : StateOrder) :
    Nat → Cursor → Option Cursor
  | 0, cursor => some cursor
  | n + 1, cursor => (step grammar lr order original cursor).bind (run grammar lr order original n)

/-- A complete replay composes independently checked finite segments. -/
inductive Reach (grammar : Grammar) (lr : Witness) (order original : StateOrder) :
    Cursor → Cursor → Prop where
  | segment {steps before after}
      (checked : run grammar lr order original steps before = some after) :
      Reach grammar lr order original before after
  | trans {first middle last}
      (left : Reach grammar lr order original first middle)
      (right : Reach grammar lr order original middle last) :
      Reach grammar lr order original first last

/-- The supplied original order replays a complete depth-first discovery
of the certified LR graph. -/
def Exact (grammar : Grammar) (lr : Witness) (order original : StateOrder) : Prop :=
  Reach grammar lr order original (start lr) (finish lr)

end

end Silmaril.Formats.Lemon.Table.Runtime.Normalization.Discovery
