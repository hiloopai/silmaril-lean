module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreProd.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes.Defs

/-! # The direct open preorder axioms beside pure generators with typed results

For `PreRes.RSig G gsrc gtrg K P src trg J din dout`, `openResTheory` has the
direct open axioms `op (prim (inl k) p) t ⊑ op (prim (inl k) q) t` whenever
`p ≤ q`, on the original effectful primitives. Here `t` is any term over the
free names, in any bound context. No axiom mentions a pure generator.

At the empty name universe it is `PreRes.resTheory`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreRes

open Silmaril.Isotope.LetCase.LocallyNameless (Tm TypedRelation)
open Structural.Finite.Stop.PureAtom.PreProd (PTy)
open Structural.Finite.Stop.PureAtom.PreEnum (ETy)
open Structural.Finite.Stop.PureAtom.PreRes (RSig)

/-- The direct open axioms of the preorder on the original primitives. -/
def openResTheory {G : Type} {α : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type}
    {P : K → Type} {src trg : K → Ty α} {J : ETy} {din : J.Idx → ETy} {dout : J.Idx → Ty α}
    [∀ k, Preorder (P k)] {ν : Type} :
    TypedRelation ν (RSig G gsrc gtrg K P src trg J din dout) (Ty α) :=
  fun {n} _ a b _ => ∃ (k : K) (p q : P k) (t : Tm ν (RSig G gsrc gtrg K P src trg J din dout) n),
    p ≤ q ∧ a = .op (RSig.eprim k p) t ∧ b = .op (RSig.eprim k q) t

end Silmaril.Isotope.LetCase.Syntactic.OpenPreRes
