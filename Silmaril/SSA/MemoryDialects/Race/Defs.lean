module

public import Silmaril.SSA.MemoryDialects.Defs
public import Silmaril.Prelude.UB.Defs

/-! # Causal order, exclusive transfers and race UB -/

@[expose] public section
namespace Silmaril.SSA.MemoryDialects

variable {V : Type}

/-- The three places at which a causal past or an exclusive cell can reside. -/
inductive Holder where
  | thread (t : Nat)
  | mutex (l : Nat)
  | result (child : Nat)
  deriving DecidableEq, Repr

/-- Directed synchronization. A fence orders local propagation only. -/
def Sync.link (t : Nat) : Sync → Option (Holder × Holder)
  | .fork i => some (.thread t, .thread i)
  | .finish => some (.thread t, .result t)
  | .join i => some (.result i, .thread t)
  | .newLock i | .release i => some (.thread t, .mutex i)
  | .acquire i | .destroy i => some (.mutex i, .thread t)
  | .fence | .detach _ => none

/-- Holders that know a particular earlier event. Retention implements program order. -/
def spread (seen : List Holder) (t : Nat) (op : Sync) : List Holder :=
  match op.link t with
  | some (src, dst) => if src ∈ seen then dst :: seen else seen
  | none => seen

def advance (seen : List Holder) : Event V → List Holder
  | .cell .. => seen
  | .sync t op => spread seen t op

/-- A temporal path can stay at a holder or cross a link when it occurs. -/
inductive Flows : Holder → List (Event V) → Holder → Prop where
  | nil {h} : Flows h [] h
  | stay {h es h'} (e) : Flows h es h' → Flows h (e :: es) h'
  | cross {h mid h' t op es} : op.link t = some (h, mid) → Flows mid es h' →
      Flows h (.sync t op :: es) h'

inductive RacePolicy where
  | writes
  | conflicts
  deriving DecidableEq, Repr

/-- Write bits of two ordinary accesses. -/
def RacePolicy.clash : RacePolicy → Bool → Bool → Bool
  | .writes, x, y => x && y
  | .conflicts, x, y => x || y

/-- Two positions in the visible log. Schedule order alone is insufficient. -/
def Race (p : RacePolicy) (es : List (Event V)) : Prop :=
  ∃ pre mid post t u a k j,
    es = pre ++ .cell t a k :: (mid ++ .cell u a j :: post) ∧
    k.ordinary ∧ j.ordinary ∧ p.clash k.writes j.writes ∧ ¬ Flows (.thread t) mid (.thread u)

/-- Check all later conflicts with one access. -/
def ordered (p : RacePolicy) (a : Nat) (write : Bool) (seen : List Holder) :
    List (Event V) → Bool
  | [] => true
  | .cell t b k :: es =>
      decide (a = b → k.ordinary → p.clash write k.writes → Holder.thread t ∈ seen) &&
        ordered p a write seen es
  | .sync t op :: es => ordered p a write (spread seen t op) es

def raceFree (p : RacePolicy) : List (Event V) → Bool
  | [] => true
  | .cell t a k :: es =>
      decide (k.ordinary → ordered p a k.writes [.thread t] es) && raceFree p es
  | .sync .. :: es => raceFree p es

/-- Tag the result of a feasible path. A racy path does not return its final state. -/
def checked {S O : Type} (m : Semantics.Operational.Labelled S (Event V) O)
    (p : RacePolicy) (s : S) (es : List (Event V)) (r : UB S) : Prop :=
  ∃ s', m.Path s es s' ∧ r = if raceFree p es then .ok s' else .ub

/-- The lock/thread SC dialect with unordered ordinary read/write and write/write UB. -/
def concurrent [DecidableEq V] := checked (sc V) .conflicts

/-- Program-level may semantics. The client supplies legal finite prefixes, including
the replies. One reachable racy prefix makes *all* final observations admissible. -/
def allows {S O : Type} (m : Semantics.Operational.Labelled S (Event V) O)
    (p : RacePolicy) (prefixes : List (Event V) → Prop) (s : S)
    (es : List (Event V)) (o : Semantics.Operational.Outcome O) : Prop :=
  (∃ bad, prefixes bad ∧ checked m p s bad .ub) ∨ (prefixes es ∧ m.Finishes s es o)

/-- One exclusive token per address, including reservations for fresh addresses. -/
abbrev Owners := Nat → Holder

/-- An arbitrary subset of the sender's cells can move. Other cells stay put. -/
def Transfer (owners : Owners) (t : Nat) (op : Sync) (next : Owners) : Prop :=
  ∀ a, next a = owners a ∨ op.link t = some (owners a, next a)

/-- A ghost proof for the *visible* actions, independent of the propagation schedule. -/
inductive Owns : Owners → List (Event V) → Owners → Prop where
  | nil {o} : Owns o [] o
  | cell {o o' t a k es} : o a = .thread t → Owns o es o' → Owns o (.cell t a k :: es) o'
  | sync {o mid o' t op es} : Transfer o t op mid → Owns mid es o' →
      Owns o (.sync t op :: es) o'

end Silmaril.SSA.MemoryDialects
