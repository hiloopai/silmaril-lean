module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreProd.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Defs

/-! # The direct open preorder axioms beside pure generators with finite inputs

For `PreFin.FinSig G gsrc gtrg K P src trg J din dout`, `openFinTheory` has the
direct open axioms `op (prim (inl k) p) t ⊑ op (prim (inl k) q) t` whenever
`p ≤ q`, on the original effectful primitives. Here `t` is any term over the
free names, in any bound context. No axiom mentions a pure generator.

At the empty name universe it is `PreFin.finTheory`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreFin

open Silmaril.Isotope.LetCase.LocallyNameless (Tm TypedRelation)
open Structural.Finite.Stop.PureAtom.PreProd (PTy)
open Structural.Finite.Stop.PureAtom.PreEnum (ETy)
open Structural.Finite.Stop.PureAtom.PreFin (FTy)
open Structural.Finite.Stop.PureAtom.PreFin (FinSig)

/-- The direct open axioms of the preorder on the original primitives. -/
def openFinTheory {G : Type} {α : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type}
    {P : K → Type} {src trg : K → Ty α} {J : ETy} {din : J.Idx → FTy} {dout : J.Idx → Ty α}
    [∀ k, Preorder (P k)] {ν : Type} :
    TypedRelation ν (FinSig G gsrc gtrg K P src trg J din dout) (Ty α) :=
  fun {n} _ a b _ => ∃ (k : K) (p q : P k) (t : Tm ν (FinSig G gsrc gtrg K P src trg J din dout) n),
    p ≤ q ∧ a = .op (FinSig.eprim k p) t ∧ b = .op (FinSig.eprim k q) t

end Silmaril.Isotope.LetCase.Syntactic.OpenPreFin
