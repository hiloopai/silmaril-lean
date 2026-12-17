module

public import Silmaril.SSA.LoopConversion.Order
public import Silmaril.SSA.LoopConversion.Rounds.Thms

/-! The SC model premises and pointwise order used in the simulation square. -/

@[expose] public section
universe u
namespace SSA.LoopConversion

open Nom SepAlg
open scoped ProdAlg

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  (M : Machine A S W) (sem : F → Set (Part A W F))

/-- The premises of Krishnaswami's bridge between segments and pools.
I0 excludes a defined model step with an empty response set. -/
structure Bridge : Prop where
  w1 : NomSepAlg.W1 A W
  eqv : M.Equivariant
  noInvent : M.NoInvent
  formulas : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ)
  i0 : ∀ a w, M.step a w ≠ some ∅

/-- Compare at the names of the fixed parameters, entry and owned heap.
The five tests quantify over larger reserves and arbitrary named observers. -/
abbrev Below [Nominal A X] [Nominal A Y] (s : Finset A) (x : X) (w : W)
    (left right : Tree S.R Y) : Prop :=
  Pool.LeRet M sem (s ∪ supp x ∪ supp w) (Tree.thrF left) (Tree.thrF right) (w, emp)

end SSA.LoopConversion
