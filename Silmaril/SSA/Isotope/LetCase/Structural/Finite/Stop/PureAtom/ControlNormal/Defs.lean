module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Defs

/-! # Conditions for normalizing control trees

- `T.OpsOK pe` says every case operator is declared pure and every request
  operator is effectful. Unlike `ControlTree.KeysOK`, case keys may repeat
  ancestor keys.
- `T.LeafOK pe F` says every leaf query is declared pure and non-product,
  and every leaf body is product-calling. Unlike `ControlTree.FillOK`, leaf
  queries may repeat ancestor keys.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Case operators are declared pure; request operators are effectful. -/
def OpsOK (pe : ε) : {n : Nat} → {Δ : BoundCtx (Ty α) n} → ControlTree Φ Δ → Prop
  | _, _, .leaf => True
  | _, _, .node f _ _ l r => IsPure pe f ∧ l.OpsOK pe ∧ r.OpsOK pe
  | _, _, .req g _ t => ¬ IsPure pe g ∧ t.OpsOK pe
  | _, _, .pair g _ _ t => ¬ IsPure pe g ∧ t.OpsOK pe
  | _, _, .sum g _ _ l r => ¬ IsPure pe g ∧ l.OpsOK pe ∧ r.OpsOK pe

/-- Every leaf query is declared pure and non-product; every leaf body is
product-calling. Leaf queries may repeat ancestor keys. -/
def LeafOK (pe : ε) : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : ControlTree Φ Δ) →
    {C : Ty α} → T.Fill C → Prop
  | _, _, .leaf, _, F =>
      (∀ i, IsPure pe (F.q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (F.q i).op)) ∧
        ProdCalls (α := α) pe F.body
  | _, _, .node _ _ _ l r, _, F => l.LeafOK pe F.1 ∧ r.LeafOK pe F.2
  | _, _, .req _ _ t, _, F => t.LeafOK pe F
  | _, _, .pair _ _ _ t, _, F => t.LeafOK pe F
  | _, _, .sum _ _ _ l r, _, F => l.LeafOK pe F.1 ∧ r.LeafOK pe F.2

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree
