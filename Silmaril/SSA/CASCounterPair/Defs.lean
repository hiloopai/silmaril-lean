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

end SSA.CASCounterPair
