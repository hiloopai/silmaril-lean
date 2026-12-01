module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Defs

/-! # The prefix key inside a branch

`branchKey f arg X` is the sum query `f(arg)` over `Δ`, read inside a branch
whose payload has type `X`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

variable {α Φ : Type} [HasTy Φ (Ty α)] {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- The prefix key read inside a branch. -/
def branchKey (f : Φ) (arg : Symbol Δ (instrSrc (τ := Ty α) f)) (X : Ty α) : Query Φ (Δ.snoc X) :=
  ⟨f, arg.rename (BoundCtx.Renaming.succ Δ X)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
