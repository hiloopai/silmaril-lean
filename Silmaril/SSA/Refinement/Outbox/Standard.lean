module

public import Silmaril.SSA.Refinement.Outbox.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlong.Thms
public import Silmaril.SSA.Krishnaswami.Std.Thr.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
public import Silmaril.SSA.Krishnaswami.Std.Specs.Thms

/-! Neel Krishnaswami, *ssa-v2*, `notes/concurrent/invariant-safety.md`
§§1, 4, N5 and H4. The formulas and heap are standard. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section

namespace SSA.Refinement.Outbox.N5

open SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

abbrev Resources (A : Type) := Part A (Heap A) (Std.Fml A)
abbrev Code (A : Type) [DecidableEq A] [Infinite A] :=
  Tree (thrSigF A (Std.Fml A) (Std.modelD16 A).sig).R PUnit.{1}

def part (l : A) (v : Val A) : Resources A := Std.statePart (Heap.single l v)
def occupied (l : A) : Std.Fml A := ⟨.ptAny l, 0⟩
def zero (l : A) : Std.Fml A := ⟨.pt l (.num 0), 0⟩

/-- Read the owned cell and discard the reply. -/
def finish (l : A) : Code A :=
  Tree.node ⟨.inl (.inl Std.SEOpD16.read), l⟩ fun _ => Tree.ret .unit

/-- Give the child a cell, let it stop immediately, join and read. -/
def program (l : A) (Q : Std.Fml A) : Code A :=
  Tree.node ⟨.inr .fork, (Q, Q)⟩
    (Sum.elim (fun a => Pool.joinN a (finish l)) (fun _ => Pool.stopN (fun _ => ⊥)))

/-- The two annotations in N5 are both l ↦ −. -/
def wide (l : A) := program l (occupied l)

end SSA.Refinement.Outbox.N5
