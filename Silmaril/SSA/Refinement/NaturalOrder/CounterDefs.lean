module

public import Silmaril.SSA.Refinement.NaturalOrder.TransferDefs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawNewlock.Thms
public import Silmaril.SSA.Krishnaswami.Std.Assn.Thms

/-! Neel Krishnaswami, *ssa-v2*, concurrent invariant safety §1.3, N8.
An independent standard-model tree. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section

namespace SSA.Refinement.NaturalOrder.N8

open Outbox.N5 Pool
variable {A : Type} [DecidableEq A] [Infinite A]

/-- Total extension of natural successor to the standard values. A name is left unchanged. -/
def next : Val A → Val A
  | .num n => .num (n+1)
  | .name a => .name a

/-- The child's only resource on entry and on stopping. -/
def half (a : A) (R : Std.Fml A) : Std.Fml A :=
  ⟨.lock (1/2) Std.half_pos' Std.half_le_one a R.body R.lv, 0⟩

def share (a : A) (R : Std.Fml A) : Resources A :=
  cell (Heap A) a ⟨1/2, false, R, Std.half_pos', Std.half_le_one⟩

abbrev Code (A : Type) [DecidableEq A] [Infinite A] := Program A (Val A)

def write (l : A) (v : Val A) (r : Code A) : Code A :=
  Tree.node ⟨.inl (.inl Std.SEOpD16.write), (l, v)⟩ fun _ => r

def deposit (a : A) : Code A := releaseN a (stopN fun _ => ⊥)

def increment (l a : A) : Code A :=
  acquireN a (read l fun v => write l (next v) (deposit a))

def finish (l a : A) : Code A := destroyN a (read l Tree.ret)

def spawn (l a : A) (R : Std.Fml A) (k : A → Code A) : Code A :=
  Tree.node ⟨.inr .fork, (half a R, half a R)⟩ (Sum.elim k (fun _ => increment l a))

def parallel (l a : A) (R : Std.Fml A) : Code A :=
  spawn l a R fun t => spawn l a R fun u => joinN t (joinN u (finish l a))

/-- One private lock guards a singleton. Each of two children increments
before stopping. The parent joins in fork order, destroys and reads. -/
def program (l : A) (R : Std.Fml A) : Code A :=
  Tree.node ⟨.inr .newlock, R⟩ fun a => parallel l a R

def wide (l : A) := program l (occupied l)

/-- The proposed single-thread replacement for both increments. -/
def serial (l : A) : Code A := write l (.num 2) (Tree.ret (.num 2))

end SSA.Refinement.NaturalOrder.N8
