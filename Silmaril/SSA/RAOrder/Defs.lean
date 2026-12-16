module

public import Silmaril.SSA.Krishnaswami.Model.Node.Thms
public import Silmaril.SSA.Krishnaswami.Model.RARefine.Thms

/-!
# Observing release/acquire programs by their separation contracts

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-par.md` §9.5(c,g).
These are new Silmaril observations for the original `raW` machine.
See `NOTICES/KrishnaswamiSSA` for authorship and source revision.
-/

@[expose] public section
namespace SSA.RAOrder
open Nom RA
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]

/-- Unframed exits whose private names avoid a finite vocabulary. The postcondition
sees only the return and final part. In particular it has no binder argument. -/
def exitPost (D : Finset A) (d : Tree (raSig A V).R X) (h : WStore A V) : Set (X × WStore A V) :=
  {p | ∃ B, Disjoint B D ∧ (raW A V).Exits d h B p.1 p.2}

/-- Preservation of the partial and total separation triples for a single postcondition.
The specification is second. Both triples quantify over all compatible external frames. -/
def Preserves (c d : Tree (raSig A V).R X) (h : WStore A V) (Q : Set (X × WStore A V)) : Prop :=
  ((raW A V).Triple d {h} Q → (raW A V).Triple c {h} Q) ∧
    ((raW A V).TripleTotal d {h} Q → (raW A V).TripleTotal c {h} Q)

/-- Compare all finitely supported separation contracts on one owned part. -/
def Contracts (c d : Tree (raSig A V).R X) (h : WStore A V) : Prop :=
  ∀ (s : Finset A) (Q : Set (X × WStore A V)), Supports (↑s : Set A) Q → Preserves c d h Q

end SSA.RAOrder
