module

public import Silmaril.SSA.Refinement.Uniform.Model.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnif2.Thms

/-!
# One private name versus the empty feedback state

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

/-- The child keeps its ticket forever. Bottom denotes divergence. -/
noncomputable def park {X} (k : ℤ) (next : Code X) : Code X :=
  Tree.node ⟨.inr .fork, (Sum.inr k, done)⟩ (Sum.elim (fun _ => next) (fun _ => ⊥))

noncomputable def issue {X} (a : Unit ⊕ ℤ) (f : ℤ → Code X) : Code X :=
  Tree.node ⟨.inl (.inl true), a⟩ fun k => park k (f k)

/-- One private name is the entire loop state. -/
noncomputable def linked (x : ℤ) : Code (Unit ⊕ ℤ) :=
  issue (.inr x) fun k => Tree.ret (.inr k)

/-- This loop has no memory of the previous key. -/
noncomputable def ranked (_ : Unit) : Code (Unit ⊕ Unit) :=
  issue (.inl ()) fun _ => Tree.ret (.inr ())

def erase (_ : ℤ) : Unit := ()

noncomputable def projected (x : ℤ) : Code (Unit ⊕ Unit) :=
  Tree.bind (linked x) (Tree.rmap erase)

/-- At feedback the parent has just the writer and arbitrary tokens. -/
def entries (X : Type) : Set (X × Share) := {e | ∃ i, e.2.1 = writer i}

abbrev initial : Share := (writer 0, emp)

end SSA.Refinement.Uniform
