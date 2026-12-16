module

public import Silmaril.SSA.BasePreservation.ValueExpansion.Thms

/-! # Folding a base loop from one typed unfolding

New S7 results for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.BasePreservation.FoldLoop
open Ref Nom SSA.Std BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l i k : sig.LTy}

/-- A variant sort and an equivariant descent relation. Partial loops
can use an unrestricted relation on unit. -/
structure Rank (N : Type) [DecidableEq N] [Infinite N] (m : Mode) where
  sort : sig.Ty
  rel : (model N).ty sort → (model N).ty sort → Prop
  perm : ∀ (π : FinPerm N) x y, rel x y → rel (π • x) (π • y)
  wf : m = .tot → WellFounded rel

/-- Inclusion of the admitted heaps at every label input. -/
def Covers (X Y : LTyR (model N) Γ k) : Prop := ∀ γ a, Y.at γ a ⊆ X.at γ a

/-- A reindexable typing with all entry and exit grades erased. -/
def Bare (S : Specs (model N)) (m : Mode) (L : LTyR (model N) Γ l)
    (t : RTm (model N) Γ l (.lab k)) (M : LTyR (model N) Γ k) : Prop :=
  On S (HeapTypicality.effects N) NoReplace (.lab m (L.seq .none) t (M.seq .none))

/-- One invariant and one exit for a loop, even when its proof combines
several types or existentially hides values. -/
def Ranked (S : Specs (model N)) (m : Mode) (L : LTyR (model N) Γ l)
    (s : RTm (model N) Γ l (.lab i)) (t : RTm (model N) Γ (.prod i k) (.lab k))
    (M : LTyR (model N) Γ k) : Prop :=
  ∃ (R : Rank N m) (K : LTyR (model N) Γ i) (V : LTyR (model N) (R.sort :: Γ) k),
    Bare S m L s K ∧ Bare S m (.prod K.wk (V.lower R.rel R.perm)) t.wk V ∧ Covers V.ex M

end SSA.BasePreservation.FoldLoop
