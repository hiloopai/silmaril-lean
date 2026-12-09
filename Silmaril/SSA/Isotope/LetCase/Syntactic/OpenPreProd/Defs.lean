module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreorder.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Defs

/-! # The direct open preorder axioms beside product-tree pure generators

For `PreProd.PrSig G gsrc gtrg K P src trg` (pure generators with product-tree
results, effectful primitives `prim k p` with a preorder on each fibre),
`openProdTheory` has the direct open axioms `op (prim k p) t ⊑ op (prim k q) t`
whenever `p ≤ q`. Here `t` is any term over the free names, in any bound
context. No axiom mentions a pure generator.

At the empty name universe it is `PreProd.prodTheory`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreProd

open Silmaril.Isotope.LetCase.LocallyNameless (Tm TypedRelation)
open Structural.Finite.Stop.PureAtom.PreProd (PrSig PTy)

/-- The direct open axioms of a preorder on the effectful primitives. -/
def openProdTheory {G : Type} {α : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type}
    {P : K → Type} {src trg : K → Ty α} [∀ k, Preorder (P k)] {ν : Type} :
    TypedRelation ν (PrSig G gsrc gtrg K P src trg) (Ty α) :=
  fun {n} _ a b _ => ∃ (k : K) (p q : P k) (t : Tm ν (PrSig G gsrc gtrg K P src trg) n), p ≤ q ∧
    a = .op (.prim k p) t ∧ b = .op (.prim k q) t

end Silmaril.Isotope.LetCase.Syntactic.OpenPreProd
