module

public import Silmaril.SSA.MemoryDialects.Defs
public import Silmaril.Logic.Separation.FirstOrder.Defs

/-! # Local specifications with typed replies

The heap and its separating conjunction use Silmaril's first-order store resource.
A queue can itself occupy a single slot, keyed by thread.
-/

@[expose] public section
namespace Silmaril.SSA.MemoryDialects
open Silmaril.Logic.Separation.FirstOrder

variable {V R : Type}

/-- Memory instructions before choosing a reply. -/
inductive Request (V : Type) : Type → Type 1 where
  | load (a : Nat) : Request V V
  | store (a : Nat) (v : V) : Request V Unit
  | alloc (v : V) : Request V Nat
  | cas (a : Nat) (expected desired : V) : Request V Bool

def Request.address : Request V R → R → Nat
  | .alloc _, a => a
  | .load a, _ | .store a _, _ | .cas a .., _ => a

def Request.access : Request V R → R → Access V
  | .load _, v => .read v
  | .store _ v, _ => .write v
  | .alloc v, _ => .alloc v
  | .cas _ x y, success => .cas x y success

def Request.event (cmd : Request V R) (t : Nat) (r : R) : Event V :=
  .cell t (cmd.address r) (cmd.access r)

/-- Fault freedom for pre-existing addresses. Fresh-name availability is
a separate progress condition since arbitrary initial heaps can be infinite. -/
def Request.safe (h : Heap V) : Request V R → Prop
  | .alloc _ => True
  | .load a | .store a _ | .cas a .. => (h a).isSome

def Request.room (h : Heap V) : Request V R → Prop
  | .alloc _ => ∃ a, h a = none
  | _ => True

def Request.drains : Request V R → Bool
  | .alloc _ | .cas .. => true
  | .load _ | .store .. => false

abbrev Pred (V : Type) := Set (Heap V)

def emp : Pred V := {empty}

def pointsTo (a : Nat) (v : V) : Pred V := {singleton a v}

def sep (P F : Pred V) : Pred V := (resource V).sep P F

/-- Safety plus a postcondition for *every* reply, including every fresh name. -/
def Triple [DecidableEq V] (P : Pred V) (cmd : Request V R) (Q : R → Pred V) : Prop :=
  ∀ h ∈ P, cmd.safe h ∧ ∀ r v, (cmd.access r).effect (h (cmd.address r)) = some v →
    Function.update h (cmd.address r) (some v) ∈ Q r

/-- Physical FIFO ownership is indexed by thread, independently of the addresses written. -/
def Buffered.queues (b : Buffered V) : Heap (Buffer V) := fun t => some (b.queue t)

end Silmaril.SSA.MemoryDialects
