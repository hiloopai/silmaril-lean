module

public import Silmaril.SSA.MemoryDialects.Race.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Finite.Basic

/-!
# Release/acquire histories for the whole-cell SSA interface

This is an occurrence-based presentation of release/acquire for the shared SSA
labels. Neel Krishnaswami's RA view machine motivates the lower bounds.
Acquired sets retain the actual releases, so no finite-map implementation or
nominal view algebra is needed here.
-/

@[expose] public section
namespace Silmaril.SSA.MemoryDialects

variable {V : Type}

namespace History

/-- Rank gives modification order at the address. The initial value precedes
every ranked write. Ranks need not increase in schedule order. -/
structure Write (V : Type) where
  addr : Nat
  value : V
  rank : Nat
  deriving DecidableEq, Repr

abbrev Past (V : Type) := Set (Write V)

/-- Numerical view for a finite acquired past. Timestamp 0 is the initial
value. Ranked writes have timestamp `rank + 1`. -/
noncomputable def frontier {p : Past V} (finite : p.Finite) (a : Nat) : Nat :=
  finite.toFinset.sup (fun x => if x.addr = a then x.rank + 1 else 0)

structure State (V : Type) where
  base : World V
  issued : Past V
  known : Holder → Past V
  release : Write V → Past V

def initial (s : World V) : State V := ⟨s, ∅, fun _ => ∅, fun _ => ∅⟩

/-- Choose an issued source at least as recent as all known writes at this
address. The initial value is admissible only with no such lower bound. -/
inductive Source (h : Heap V) (issued known : Past V) (a : Nat) :
    Option V → Option (Write V) → Prop where
  | initial : (∀ x ∈ known, x.addr ≠ a) → Source h issued known a (h a) none
  | message {x} : x ∈ issued → x.addr = a → (∀ y ∈ known, y.addr = a → y.rank ≤ x.rank) →
      Source h issued known a (some x.value) (some x)

/-- Evaluate each coordinate at its modification-order maximum. -/
def Reflects (base : Heap V) (writes : Past V) (h : Heap V) : Prop :=
  ∀ a, ∃ src, Source base writes writes a (h a) src

def State.acquire (s : State V) (t : Nat) (src : Option (Write V)) : State V :=
  match src with
  | none => s
  | some x => { s with known := Function.update s.known (.thread t)
                        (s.known (.thread t) ∪ s.release x) }

def State.publish [DecidableEq V] (s : State V) (t : Nat) (x : Write V) : State V :=
  let seen := insert x (s.known (.thread t))
  { s with issued := insert x s.issued, known := Function.update s.known (.thread t) seen,
           release := Function.update s.release x seen }

def State.sync (s : State V) (t : Nat) (op : Sync) (c : Control) : State V :=
  { s with base := { s.base with control := c }
           known := match op.link t with
             | none => s.known
             | some (src, dst) => Function.update s.known dst (s.known dst ∪ s.known src) }

/-- Independent memory steps. No buffers or silent transitions. -/
inductive Step [DecidableEq V] : State V → Event V → State V → Prop where
  | read {s t a v src} : (s.base.control.thread t).live → s.base.control.atomic a = false →
      Source s.base.heap s.issued (s.known (.thread t)) a (some v) src →
      Step s (.cell t a (.read v)) (s.acquire t src)
  | write {s t} (x : Write V) : (s.base.control.thread t).live →
      s.base.control.atomic x.addr = false → (s.base.heap x.addr).isSome →
      (∀ y ∈ s.issued, y.rank ≠ x.rank) →
      (∀ y ∈ s.known (.thread t), y.addr = x.addr → y.rank < x.rank) →
      Step s (.cell t x.addr (.write x.value)) (s.publish t x)
  | direct {s s' t a k} : k.drains → SCStep s.base (.cell t a k) s' →
      Step s (.cell t a k) { s with base := s' }
  | sync {s t op c} : s.base.control.step t op = .ok c →
      Step s (.sync t op) (s.sync t op c)

/-- Invariants of a history reached from an initially empty past. -/
structure Valid (s : State V) : Prop where
  unique : ∀ x ∈ s.issued, ∀ y ∈ s.issued, x.rank = y.rank → x = y
  typed : ∀ x ∈ s.issued, (s.base.heap x.addr).isSome ∧ s.base.control.atomic x.addr = false
  known : ∀ h, s.known h ⊆ s.issued
  release : ∀ x ∈ s.issued, x ∈ s.release x ∧ s.release x ⊆ s.issued

/-- Agreement on the control table and on the coherence-last heap. -/
def Endpoint (r : State V) (s : World V) : Prop :=
  r.base.control = s.control ∧ Reflects r.base.heap r.issued s.heap

end History

def ra (V : Type) [DecidableEq V] :
    Semantics.Operational.Labelled (History.State V) (Event V) (Heap V) where
  step s e s' := match e with
    | some op => History.Step s op s'
    | none => False
  observe s o := s.base.control.done ∧ ∃ h, History.Reflects s.base.heap s.issued h ∧ o = .returned h

end Silmaril.SSA.MemoryDialects
