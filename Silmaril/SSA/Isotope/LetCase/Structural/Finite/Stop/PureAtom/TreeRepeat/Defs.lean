module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Defs

/-! # Leaf conditions allowing exact ancestor repeats

`T.LeafOK pe F` says every leaf query is declared pure and non-product, and
every leaf body is product-calling. `T.NodesPure pe` says every node
operator is declared pure. Unlike `SumTree.FillOK`, leaf queries may
exactly repeat the weakened keys of their ancestor nodes.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Every leaf query is declared pure and non-product; every leaf body is
product-calling. Leaf queries may repeat ancestor keys. -/
def LeafOK (pe : ε) : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : SumTree Φ Δ) →
    {C : Ty α} → T.Fill C → Prop
  | _, _, .leaf, _, F =>
      (∀ i, IsPure pe (F.q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (F.q i).op)) ∧
        ProdCalls (α := α) pe F.body
  | _, _, .node _ _ _ l r, _, F => l.LeafOK pe F.1 ∧ r.LeafOK pe F.2

/-- Every node operator is declared pure. -/
def NodesPure (pe : ε) : {n : Nat} → {Δ : BoundCtx (Ty α) n} → SumTree Φ Δ → Prop
  | _, _, .leaf => True
  | _, _, .node f _ _ l r => IsPure pe f ∧ l.NodesPure pe ∧ r.NodesPure pe

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree
