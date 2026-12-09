module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Defs

/-! # Recalling a pure key after a request

- `LeafKit.Lawful K`: renaming commutes with the residual term and keeps
  `ok`.
- `recallRen j h`: the typed contraction sending the newest slot to the
  earlier payload slot `j`, and every other slot to itself.

The specialized request step is built from `stepKit`, `TestTree.mapKeys`,
`TestTree.mapLF` and `recallRen`. See `Recall/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Tm)

variable {α Φ : Type} [HasTy Φ (Ty α)] {C : Ty α}

/-- Renaming commutes with the term and preserves `ok`. -/
def LeafKit.Lawful (K : LeafKit Φ C) : Prop :=
  (∀ {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m} (W : BoundCtx.Renaming Γ Γ')
    (x : K.Leaf Γ), K.term (K.rename W x) = (K.term x).rename W.toFun) ∧
  (∀ {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m} (W : BoundCtx.Renaming Γ Γ')
    (x : K.Leaf Γ), K.ok x → K.ok (K.rename W x))

/-- The contraction sending the newest slot to the payload slot `j`. -/
def recallRen {n : Nat} {Γ : BoundCtx (Ty α) n} (j : Fin n) {X : Ty α} (h : Γ.get j = X) :
    BoundCtx.Renaming (Γ.snoc X) Γ :=
  ⟨Fin.cases j id, by
    intro i
    cases i using Fin.cases with
    | zero => exact h
    | succ i => rfl⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
