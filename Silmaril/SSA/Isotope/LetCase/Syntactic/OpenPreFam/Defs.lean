module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreProd.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam.Defs

/-! # The direct open preorder axioms beside a family of enumeration generators

For `PreFam.FSig G gsrc gtrg K P src trg J din dout`, `openFamTheory` has the
direct open axioms `op (prim (inl k) p) t ⊑ op (prim (inl k) q) t` whenever
`p ≤ q`, on the original effectful primitives. Here `t` is any term over the
free names, in any bound context. No axiom mentions a pure generator.

At the empty name universe it is `PreFam.famTheory`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreFam

open Silmaril.Isotope.LetCase.LocallyNameless (Tm TypedRelation)
open Structural.Finite.Stop.PureAtom.PreProd (PTy)
open Structural.Finite.Stop.PureAtom.PreEnum (ETy)
open Structural.Finite.Stop.PureAtom.PreFam (FSig)

/-- The direct open axioms of the preorder on the original primitives. -/
def openFamTheory {G : Type} {α : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type}
    {P : K → Type} {src trg : K → Ty α} {J : ETy} {din dout : J.Idx → ETy}
    [∀ k, Preorder (P k)] {ν : Type} :
    TypedRelation ν (FSig G gsrc gtrg K P src trg J din dout) (Ty α) :=
  fun {n} _ a b _ => ∃ (k : K) (p q : P k) (t : Tm ν (FSig G gsrc gtrg K P src trg J din dout) n),
    p ≤ q ∧ a = .op (FSig.eprim k p) t ∧ b = .op (FSig.eprim k q) t

end Silmaril.Isotope.LetCase.Syntactic.OpenPreFam
