module

public import Silmaril.SSA.Refinement.OpenLock.Standard.Defs
public import Silmaril.SSA.Krishnaswami9BA.Thread.SafeDChoice.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolShows.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms

/-! # A fork across a sequential boundary

Independent Silmaril example for **Neel Krishnaswami**’s *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14 (T4–T5), revision
`7b691110cf1b4674d6bfa5a0a45aeaf3c4f6554a`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section

namespace SSA.DeterministicThroughBind.Lock

open Nom SepAlg Pool Refinement.OpenLock
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A]

abbrev Code (A X : Type) [DecidableEq A] [Infinite A] :=
  Tree (thrSigF A (Std.Fml A) (Std.modelD16 A).sig).R X

abbrev Resource (A : Type) := Part A (Heap A) (Std.Fml A)

/-- Both participants take half of an initially held lock protecting emp. -/
def whole (ℓ : A) : Resource A := cell (Heap A) ℓ (LCell.full true (Standard.emptyInv A))

def share (ℓ : A) (held : Bool) : Resource A :=
  cell (Heap A) ℓ (half held (Standard.emptyInv A))

/-- The child's initial and stop parts are the same unheld half. -/
def ticket (ℓ : A) : Std.Fml A :=
  ⟨.lock (1 / 2) (by norm_num) (by norm_num) ℓ .emp 0, 0⟩

/-- Choose whether to stop or diverge, using the actual standard flip. -/
def finish (A X : Type) [DecidableEq A] [Infinite A] : Code A X :=
  let C := (Std.modelD16 A).flipS
  Tree.bind (Tree.thrF (Tree.op C.ch)) (C.pick (stopN (fun _ => ⊥)) ⊥)

def worker (ℓ : A) : Code A X := acquireN ℓ (releaseN ℓ (finish A X))

/-- The parent keeps the held half and gains a fresh child handle. -/
def spawn (ℓ : A) (parent : Code A X) : Code A X :=
  Tree.node ⟨.inr .fork, (ticket ℓ, ticket ℓ)⟩
    (Sum.elim (fun _ => parent) (fun _ => worker ℓ))

def first (ℓ : A) (x : X) : Code A X := spawn ℓ (Tree.ret x)

def unlock (ℓ : A) (x : X) : Code A X := releaseN ℓ (Tree.ret x)

/-- The continuation can release the lock before the child stops. -/
def together (ℓ : A) (x : X) : Code A X := spawn ℓ (unlock ℓ x)

/-- The precise information passed to the next round includes the held share. -/
def owns (ℓ : A) (p : Resource A) : Prop :=
  ∃ q, Join q (share ℓ true) p

end SSA.DeterministicThroughBind.Lock
