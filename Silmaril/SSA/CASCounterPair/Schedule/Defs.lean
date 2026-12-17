module

public import Silmaril.SSA.CASCounterPair.Defs

/-! Concrete scheduler states between fork and join. The two increments
share a location and have separate continuations and views. -/

@[expose] public section
namespace SSA.CASCounterPair

open RAV
variable {A : Type}

inductive Side where
  | parent | child
  deriving DecidableEq

def Side.other : Side → Side
  | .parent => .child
  | .child => .parent

/-- The parent's result, given the identity of the first successful writer. -/
def Side.result : Side → ℕ
  | .parent => 0
  | .child => 1

def Side.id (a : A) : Side → Thr A
  | .parent => Thr.main
  | .child => .inl a

/-- What the original increment does with a successful result. -/
noncomputable def finish (a : A) : Side → Val A → Code A
  | .parent, x => Tree.node ⟨.inr .join, a⟩ (fun _ => Tree.ret x)
  | .child, _ => Tree.node ⟨.inr .stop, .unit⟩ PEmpty.elim

/-- An original increment at an arbitrary loop argument, then its continuation. -/
noncomputable def attempt (l a : A) (i : Side) (x : Val A) : Code A :=
  Tree.bind (Tree.forget (Tree.dagger (Atomic.incrBody (Atomic.CASUse.IFml A) l) x)) (finish a i)

inductive Slot where
  | trying (expected : ℕ)
  | finished (replaced : ℕ)

/-- Offset in the publication history of this thread's local view. -/
def Slot.time : Slot → ℕ
  | .trying n => n
  | .finished n => n + 1

noncomputable def Slot.code (l a : A) (i : Side) : Slot → Code A
  | .trying n => attempt l a i (.num n)
  | .finished n => finish a i (.num n)

/-- The two possible orders of the three comparisons, followed by join. -/
inductive Phase where
  | race
  | won (first : Side)
  | retry (first : Side)
  | both (first : Side)
  | joined (first : Side)

def Phase.slot (p : Phase) (i : Side) : Slot :=
  match p with
  | .race => .trying 0
  | .won f => if i = f then .finished 0 else .trying 0
  | .retry f => if i = f then .finished 0 else .trying 1
  | .both f | .joined f => if i = f then .finished 0 else .finished 1

def Phase.writes : Phase → ℕ
  | .race => 0
  | .won _ | .retry _ => 1
  | .both _ | .joined _ => 2

/-- Number of pool steps left, including join. -/
def Phase.remaining : Phase → ℕ
  | .race => 4
  | .won _ => 3
  | .retry _ => 2
  | .both _ => 1
  | .joined _ => 0

/-- Either increment can win initially. The first success fixes the order. -/
def Phase.allows (p : Phase) (f : Side) : Prop :=
  match p with
  | .race => True
  | .won i | .retry i | .both i | .joined i => f = i

/-- Success, mismatch, success, join. The mismatch and second success
are both by the other thread. -/
inductive Next : Phase → Phase → Prop where
  | win (i) : Next .race (.won i)
  | miss (i) : Next (.won i) (.retry i)
  | hit (i) : Next (.retry i) (.both i)
  | join (i) : Next (.both i) (.joined i)

/-- The actor, expected value and next phase of each CAS. -/
inductive Turn : Phase → Side → ℕ → Phase → Prop where
  | win (i) : Turn .race i 0 (.won i)
  | miss (i) : Turn (.won i) i.other 0 (.retry i)
  | hit (i) : Turn (.retry i) i.other 1 (.both i)

/-- Both successful comparisons replace the current number. -/
def Phase.reply (p : Phase) (k : ℕ) : Val A ⊕ PUnit.{1} :=
  if k = p.writes then .inr .unit else .inl (.num p.writes)

variable [DecidableEq A]

abbrev Pool (A : Type) [DecidableEq A] := St A (Atomic.asig A) (Val A)

noncomputable def Phase.pool (l a : A) (p : Phase) : Pool A :=
  match p with
  | .joined i => St.init (Tree.ret (.num i.result))
  | _ => (St.init ((p.slot .parent).code l a .parent)).addThr a ((p.slot .child).code l a .child)

def Phase.views (V : RA.View A) (l a : A) (t : ℕ) (p : Phase) : Views A :=
  match p with
  | .joined _ => Views.init (V.set l (t + 2))
  | _ => (Views.init (V.set l (t + (p.slot .parent).time))).setView (.inl a)
      (V.set l (t + (p.slot .child).time))

def Phase.mem (m : Mem A) (V : RA.View A) (l : A) (t : ℕ) (ht : 0 < t) (p : Phase) : Mem A :=
  m.insert l ⟨CASCounterTermination.history V l t ht p.writes⟩

def Phase.heap (h : Heap A) (l : A) (p : Phase) : Heap A :=
  h.set l (.num p.writes)

end SSA.CASCounterPair
