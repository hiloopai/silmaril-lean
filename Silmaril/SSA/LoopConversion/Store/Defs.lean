module

public import Silmaril.SSA.LoopConversion.Simulation
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlong.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolThr.Thms

/-!
# Delaying stores to the exits of a loop

Krishnaswami's second heap conversion in `notes/concurrent/ghost.md`,
lines 315–320. The cell is exclusively owned. The loop control depends
on the current parameter. The direction of the conversion matters.
-/

@[expose] public section
namespace SSA.LoopConversion.Store

open Designated.SC.Std

variable {A X Y : Type} [DecidableEq A] [Infinite A]

/-- One standard heap write with its unit response discarded. -/
noncomputable def write (l : A) (v : Val A) (x : X) : (model A).T X :=
  Tree.node (writeA l v) (fun _ => Tree.ret x)

/-- Restore the representation invariant that the cell contains the current value. -/
noncomputable def flush (l : A) (value : X → Val A) (x : X) : (model A).T X :=
  write l (value x) x

/-- The parameter is current. Only an exit writes the cell. -/
noncomputable def deferred (l : A) (value : X → Val A) (next : X → Y ⊕ X) (x : X) :
    (model A).T (Y ⊕ X) :=
  match next x with
  | .inl y => write l (value x) (.inl y)
  | .inr x' => Tree.ret (.inr x')

/-- The cell and parameter start in agreement. Every backedge writes the new value. -/
noncomputable def eager (l : A) (value : X → Val A) (next : X → Y ⊕ X) (x : X) :
    (model A).T (Y ⊕ X) :=
  match next x with
  | .inl y => Tree.ret (.inl y)
  | .inr x' => write l (value x') (.inr x')

end SSA.LoopConversion.Store
