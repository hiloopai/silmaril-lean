module

public import Silmaril.Logic.Institution.Examples.FirstOrder

@[expose] public section

/-! # First-order languages over fixed sorts -/

namespace Silmaril.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution.Examples

/-- The operation and relation symbols of a first-order language over the common sorts `S`.
Equality is part of the underlying FOL syntax. -/
structure Language (S : Type) where
  Op : (n : Nat) → (Fin n → S) → S → Type
  Rel : (n : Nat) → (Fin n → S) → Type

namespace Language

variable {S : Type}

/-- View a language over fixed sorts as a signature of the FOL institution. -/
def toFOL (L : Language S) : FOL.Signature where
  S := S
  Op := L.Op
  Rel := L.Rel

/-- Disjoint union of the operation and relation symbols at each profile, over the same sorts. -/
def sum (L R : Language S) : Language S where
  Op n w s := Sum (L.Op n w s) (R.Op n w s)
  Rel n w := Sum (L.Rel n w) (R.Rel n w)

/-- Include the left language into the sum, fixing the sorts. -/
def inl (L R : Language S) : FOL.Signature.Hom L.toFOL (L.sum R).toFOL where
  sorts := id
  ops := Sum.inl
  rels := Sum.inl

/-- Include the right language into the sum, fixing the sorts. -/
def inr (L R : Language S) : FOL.Signature.Hom R.toFOL (L.sum R).toFOL where
  sorts := id
  ops := Sum.inr
  rels := Sum.inr

end Language

end Silmaril.Logic.Smt.NelsonOppen
