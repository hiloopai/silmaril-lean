module

public import Silmaril.SSA.RAOpenRuns.Order.Defs
public import Silmaril.SSA.RARunContexts.Thms

/-! Typed fillings for Neel Krishnaswami's open program grammar. -/

@[expose] public section

namespace SSA.RAOpenRuns

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A W Mem F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] [Nominal A X] {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {H : ActSig.{0}} [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)]
  (R : Over M Mem) (sem : F → Set (Part A W F))

/-- Compare each invocation in all compatible open observers at its declared precondition. -/
def FillLe (ty : HoleTy A W F H) (s : Finset A) (r r' : Fill A S F H) : Prop :=
  ∀ k (γ : H.Arg k) D p, s ⊆ D → supp γ ⊆ D → supp p ⊆ D → p ∈ ty.pre k γ →
    LeRet R sem D (r k γ) (r' k γ) p

/-- Both fillings meet the postcondition and refine each other in open RA pools. -/
structure Equation (ty : HoleTy A W F H) (s : Finset A) (r r' : Fill A S F H) : Prop where
  left : V4b3f8f5b.SC.Pool.Fill.HasRuns M sem ty s r
  right : V4b3f8f5b.SC.Pool.Fill.HasRuns M sem ty s r'
  forward : FillLe R sem ty s r r'
  backward : FillLe R sem ty s r' r

end SSA.RAOpenRuns
