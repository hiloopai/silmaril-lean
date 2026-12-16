module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms
public import Silmaril.SSA.Refinement.Outbox.N5
public import Silmaril.SSA.Refinement.NoFault.Defs

/-!
# Reading the child's cell before joining

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/ra/later.md` §8 at
`5f29657e4c03b9bd407e591ba9a912bad3c82c35`. Use the same SC heap,
cell annotations and run predicate as in the test of N5.
-/

@[expose] public section
noncomputable section
namespace SSA.Refinement.ReadBeforeJoin

open Outbox.N5
variable {A : Type} [DecidableEq A] [Infinite A]

/-- The parent reads the cell it transferred to the child, then joins. -/
def early (l : A) (child : Code A) : Code A :=
  Tree.node ⟨.inr .fork, (occupied l, occupied l)⟩
    (Sum.elim (fun a => Tree.node ⟨.inl (.inl Std.SEOpD16.read), l⟩
      fun _ => Pool.joinN a (Tree.ret .unit)) (fun _ => child))

/-- In §8 the child writes one and stops. -/
def program (l : A) : Code A :=
  early l (Tree.node ⟨.inl (.inl Std.SEOpD16.write), (l, .num 1)⟩
    fun _ => Pool.stopN (fun _ => ⊥))

end SSA.Refinement.ReadBeforeJoin
