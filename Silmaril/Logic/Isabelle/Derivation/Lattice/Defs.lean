module

public import Silmaril.Logic.Isabelle.Derivation.Thms

@[expose] public section

/-! # Same-syntax inclusion and deductive closure -/

namespace Silmaril.Logic.Isabelle.Derivation

open CategoryTheory Institution Isabelle.Pure Consequence
open Institution.Metatheory (HolSig)

/-- Every judgment, with its signature, premises and both local contexts unchanged. -/
def Included (A B : Axioms) : Prop := judgments A ≤ judgments B

/-- Stable families of theorems. Use the Tarskian closure of the base Pure entailment
relation, without assuming completeness for the standard models. -/
def theorems (A : Axioms) : Axioms where
  obj S := ((logic.{0} ⊥).er S).closure (A.obj S)
  map σ _ d := (logic.{0} ⊥).mono _ (Set.image_subset_iff.mpr (A.map σ))
    ((logic.{0} ⊥).map_derives σ d)

/-- Signature stability lets the pointwise closure act on the raw family lattice. -/
def closure : ClosureOperator Axioms where
  toFun := theorems
  monotone' _ _ h S := ((logic.{0} ⊥).er S).closure.monotone (h S)
  le_closure' A S := ((logic.{0} ⊥).er S).closure.le_closure (A.obj S)
  idempotent' A := Subfunctor.ext (funext fun S =>
    ((logic.{0} ⊥).er S).closure.idempotent (A.obj S))

/-- Presentations with the derivability preorder. The order on `Axioms` itself stays raw. -/
structure Deductive where
  axioms : Axioms

instance : Preorder Deductive := Preorder.lift fun D => judgments D.axioms

/-- Canonical representatives of presentations modulo mutual derivability. -/
abbrev ClosedTheory := closure.Closeds

instance : CompleteLattice ClosedTheory := closure.gi.liftCompleteLattice

def generated (A : Axioms) : ClosedTheory := closure.toCloseds A

end Silmaril.Logic.Isabelle.Derivation
