module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal.Defs

/-! # Programs of tests, requests and returns

A `ControlTree` interleaves fixed pure case tests and effectful requests in
any finite pattern. `RetOK` asks that every leaf be a return: no query
block, and a pure body with product-free calls.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Pure)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {C : Ty α}

/-- A return leaf: no query block, and a pure body with product-free calls. -/
def RetLeaf (pe : ε) {n : Nat} {Γ : BoundCtx (Ty α) n} : LeafFill Φ Γ C → Prop
  | ⟨0, _, b, _⟩ => Pure pe b ∧ ProdCalls (α := α) pe b
  | ⟨_ + 1, _, _, _⟩ => False

/-- Every leaf is a return. -/
def ControlTree.RetOK (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    T.Fill C → Prop
  | _, _, .leaf, F => RetLeaf pe F
  | _, _, .node _ _ _ l r, F => ControlTree.RetOK pe l F.1 ∧ ControlTree.RetOK pe r F.2
  | _, _, .req _ _ t, F => ControlTree.RetOK pe t F
  | _, _, .pair _ _ _ t, F => ControlTree.RetOK pe t F
  | _, _, .sum _ _ _ l r, F => ControlTree.RetOK pe l F.1 ∧ ControlTree.RetOK pe r F.2

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
