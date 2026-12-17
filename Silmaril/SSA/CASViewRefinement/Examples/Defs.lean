module

public import Silmaril.SSA.CASViewRefinement.Defs
public import Silmaril.SSA.CASDiscard.Thms

/-! A returning test on Neel Krishnaswami's atomic RA scheduler. -/

@[expose] public section
namespace SSA.CASViewRefinement.Examples

open Nom RAV

/-- Return the reply to the last CAS in the author's §8.1 test. -/
noncomputable def test {A : Type} [DecidableEq A] [Infinite A] (l : A) :
    Tree (thrSig A (Atomic.asig A)).R (Val A ⊕ PUnit.{1}) :=
  Tree.node ⟨.inl (.inr .cas), (l, .num 5, .num 6)⟩ Tree.ret

end SSA.CASViewRefinement.Examples
