module

public import Silmaril.SSA.CASCounterTermination.Thms

/-! A new fork/join client of Neel Krishnaswami's original
`ssa-v2` increment at 23870e57. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.CASCounterPair

open RAV
open Atomic hiding IFml
open CASUse
variable {A : Type}

abbrev Annotated (A : Type) := Tree (thrSigF A (IFml A) (Atomic.asig A)).R (Val A)
abbrev Code (A : Type) := Tree (thrSig A (Atomic.asig A)).R (Val A)

/-- The child receives this half token and returns it via its handle. -/
def half (l : A) : IFml A := .tok (1 / 2) l .counter

/-- Join returns unit. Keep the parent's own increment result. -/
noncomputable def collect (a : A) (x : Val A) : Annotated A :=
  Tree.bind (joinOp (IFml A) a) fun _ => Tree.ret x

/-- Run the same original increment on the same cell in both threads. -/
noncomputable def contend (l : A) : Annotated A :=
  Tree.node ⟨.inr .fork, (half l, half l)⟩ (Sum.elim
    (fun a => Tree.bind (incr (IFml A) l) (collect a))
    (fun _ => Tree.bind (incr (IFml A) l) fun _ => stopT A (IFml A) (Val A)))

/-- A single allocation before either thread increments. -/
noncomputable def client (A : Type) : Annotated A :=
  Tree.bind (opA (IFml A) (.inr .allocAt) (Val.num 0)) contend

/-- Erase resource annotations, retaining value-carrying CAS replies. -/
noncomputable abbrev program (A : Type) : Code A := Tree.forget (client A)

open Nom
variable [DecidableEq A] [Infinite A]

/-- Concrete RA exit before restriction of private names. Both the
counter location and the joined thread name are in the binder. -/
def RAOutcome (m : Mem A) (V : RA.View A) (B : Finset A) (x : Val A)
    (U : RA.View A) (n : Mem A) : Prop :=
  (x = .num 0 ∨ x = .num 1) ∧ ∃ l a t, ∃ ht : 0 < t,
    B = {l, a} ∧ l ∉ supp m ∪ supp V ∧ a ∉ insert l (supp m ∪ supp V) ∧
    U = V.set l (t + 2) ∧ n = m.insert l ⟨CASCounterTermination.history V l t ht 2⟩

/-- Concrete strong SC exit. Only the new counter cell is written. -/
def SCOutcome (h : Heap A) (B : Finset A) (x : Val A) (g : Heap A) : Prop :=
  (x = .num 0 ∨ x = .num 1) ∧ ∃ l a,
    B = {l, a} ∧ l ∉ supp h ∧ a ∉ insert l (supp h) ∧ g = h.set l (.num 2)

end SSA.CASCounterPair
