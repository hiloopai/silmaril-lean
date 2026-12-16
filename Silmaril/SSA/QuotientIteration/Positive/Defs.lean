module

public import Silmaril.SSA.QuotientIteration.Typed.Thms
public import Silmaril.SSA.QuotientIteration.Fork.Thms

/-! # A typed two-round loop that requires a positive initial resource -/

@[expose] public section

namespace Silmaril.SSA.QuotientIteration.Positive

open _root_.SSA Nom PoolBisimCounter Fork
open scoped PoolBisimCounter

/-- The underlying natural-number resource is positive. No tokens are required. -/
def pos (X : Type) (_ : Finset ℤ) : Set (X × Share) := {v | 0 < v.2.1}

theorem pos_mono (X : Type) : Monotone (pos X) := fun _ _ _ => subset_rfl

/-- Check the resource, then advance to the exit round. -/
noncomputable def advance : Tree (thrSigF ℤ Unit sig).R (Unit ⊕ PC) :=
  _root_.SSA.Tree.node ⟨.inl .check, ()⟩ (fun _ => Tree.ret (.inr (.inr ())))

noncomputable def step : PC → Code (Unit ⊕ PC) :=
  Sum.elim (fun _ => Tree.fs ℤ advance) (fun _ => FsTree.ret (.inl ()))

def first : Typed.Entry ∅ (pos PC) :=
  ⟨∅, .inl (), (1, (SepAlg.emp : Share).2), Finset.Subset.rfl, (fun _ _ => rfl), Nat.zero_lt_succ 0⟩

end Silmaril.SSA.QuotientIteration.Positive
