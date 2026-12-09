module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreProd.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Defs

/-! # The direct open preorder axioms beside pure generators

For the mixed-purity signature `PreGen.GSig G gsrc gty K P src trg` (pure
generators `gen g : gsrc g → gty g` with atom results, effectful primitives
`prim k p` with a preorder on each fibre), `openGenTheory` has the direct open
axioms `op (prim k p) t ⊑ op (prim k q) t` whenever `p ≤ q`. Here `t` is any
term over the free names, in any bound context. It may contain nested pure
generator applications, free names and effectful calls. No axiom mentions a
pure generator.

At the empty name universe it is `PreGen.genTheory`. It is
`OpenPreProd.openProdTheory` at atom results.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreGen

open Silmaril.Isotope.LetCase.LocallyNameless (Tm TypedRelation)
open Structural.Finite.Stop.PureAtom.PreGen (GSig)

/-- The direct open axioms of a preorder on the effectful primitives. -/
abbrev openGenTheory {G : Type} {α : Type} {gsrc : G → Ty α} {gty : G → α} {K : Type}
    {P : K → Type} {src trg : K → Ty α} [∀ k, Preorder (P k)] {ν : Type} :
    TypedRelation ν (GSig G gsrc gty K P src trg) (Ty α) :=
  OpenPreProd.openProdTheory

end Silmaril.Isotope.LetCase.Syntactic.OpenPreGen
