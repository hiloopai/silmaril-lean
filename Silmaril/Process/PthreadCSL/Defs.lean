module

public import Silmaril.Process.Mt.Pthread.Thms
public import Silmaril.Process.Mt.Csl.Thms

/-! # Mutex invariants for thread-modular process CSL -/

@[expose] public section

namespace Silmaril.Process.PthreadCSL

open Mt.Csl Mt.Pthread

variable {A V : Type}

abbrev Memory (A V : Type) := PSt × Heap A V
abbrev Part (A V : Type) := Heap (Bool ⊕ A) (MutexSt ⊕ V)

/-- Two logical observations of the same mutex. The bank always holds
the first. Only the holder has the second while the mutex is taken. -/
def store (k : Nat) : Store (Memory A V) (Bool ⊕ A) (MutexSt ⊕ V) where
  get m
    | .inl _ => some (.inl (m.1.mtx k))
    | .inr a => (m.2 a).map Sum.inr

/-- Extend an actual primitive with an independent payload heap. -/
def lift (p : PrimSpec PSt) : PrimSpec (Memory A V) where
  fault t args m := p.fault t args m.1
  step t args m r n := p.step t args m.1 r n.1 ∧ n.2 = m.2

def packet (left right : Option MutexSt) (h : Heap A V) : Part A V
  | .inl false => left.map Sum.inl
  | .inl true => right.map Sum.inl
  | .inr a => (h a).map Sum.inr

def idle (kind : Kind) : MutexSt := { kind }
def taken (kind : Kind) (t : Nat) : MutexSt := (idle kind).take t

def held (kind : Kind) (t : Nat) (h : Heap A V) : Part A V :=
  packet none (some (taken kind t)) h

inductive Invariant (kind : Kind) (L : HProp A V) : Part A V → Prop
  | available {h} : L h → Invariant kind L (packet (some (idle kind)) (some (idle kind)) h)
  | occupied (t) : Invariant kind L (packet (some (taken kind t)) none Heap.empty)

def acquireSpec (poll : Bool) := if poll then mutexTrylock else mutexLock

/-- Success delivers the ticket and payload. Failure leaves the part empty. -/
def obtained (kind : Kind) (poll : Bool) (L : HProp A V) (t r : Nat) (w : Part A V) : Prop :=
  (r = 0 ∧ ∃ h, L h ∧ w = held kind t h) ∨
  (w = Heap.empty ∧ (if poll then r = EBUSY else kind = .errorcheck ∧ r = EDEADLK))

end Silmaril.Process.PthreadCSL
