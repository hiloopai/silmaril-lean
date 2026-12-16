module

public import Silmaril.SSA.AtomicVisibility.Runs.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Flip.Thms

/-!
# Regaining the whole token

A new client of Neel Krishnaswami's atomic pool and fractional triple
rules (*ssa-v2*, concurrent `ra/cas.md` §§3, 6). See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.AtomicVisibility.Example

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- A handle promises half the token. The protocol itself deposits nothing. -/
def sem : RSem A (CMem A Unit) (A ⊕ Unit)
  | .inl l => atTok (A ⊕ Unit) (1/2) l ()
  | .inr _ => fun _ => {emp}

/-- Every payload has the empty protocol. -/
def app (_ : Unit) (_ : Val A) : A ⊕ Unit := .inr ()

/-- The result is a location with the whole token. -/
def post (l : A) : VAssn A Unit (A ⊕ Unit) := atTok (A ⊕ Unit) 1 l ()

/-- The child attempts to publish one and then stops. -/
noncomputable def writer (l : A) : Tree (thrSigF A (A ⊕ Unit) (Atomic.asig A)).R A :=
  Tree.bind (opA (A ⊕ Unit) (.inr .cas) (l, Val.num 0, Val.num 1)) fun _ => stopT A (A ⊕ Unit) A

/-- The parent joins the child and returns the location. -/
noncomputable def parent (l a : A) : Tree (thrSigF A (A ⊕ Unit) (Atomic.asig A)).R A :=
  Tree.bind (joinOp (A ⊕ Unit) a) fun _ => Tree.ret l

/-- Both parties get a half token. -/
noncomputable def spawn (l : A) : Tree (thrSigF A (A ⊕ Unit) (Atomic.asig A)).R A :=
  Tree.node ⟨.inr .fork, (Sum.inl l, Sum.inl l)⟩ (Sum.elim (parent l) fun _ => writer l)

/-- Allocate the initial zero, then fork. -/
noncomputable def program (A : Type) [DecidableEq A] [Infinite A] :
    Tree (thrSigF A (A ⊕ Unit) (Atomic.asig A)).R A :=
  Tree.bind (opA (A ⊕ Unit) (.inr .allocAt) (Val.num 0)) spawn

/-- Empty initial memory, view, name set and reserve. -/
noncomputable def start (A : Type) [DecidableEq A] [Infinite A] : World A Unit (A ⊕ Unit) A :=
  initial (fun _ => .inr ()) (fun _ => .inr ()) ∅ RA.View.zero (program A) emp emp

end SSA.AtomicVisibility.Example
