module

public import Silmaril.SSA.AssertionSigma.Presheaf.Thms
public import Silmaril.SSA.AssertionSigma.Representation.Thms

/-! # Extending a transformer on open predicates to stagewise powersets -/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma.Dominance

open CategoryTheory Opposite

universe u

variable {C : Type u} [SmallCategory C] {D : Dominance C} {A B : PSh C}

/-- Candidate action on all tests at each stage, including non-open tests. -/
abbrev Stages (A B : PSh C) := (i : C) → Set (B.obj (op i)) → Set (A.obj (op i))

/-- Cut out the given stage of an external predicate. -/
def slice (Q : Set (Points A)) (i : C) : Set (A.obj (op i)) := {x | ⟨i, x⟩ ∈ Q}

/-- Laws on an extension. Restriction of a successful observation must
succeed on the direct image. The truth sieve of definedness must be open. -/
structure Coherent (D : Dominance C) (F : Stages A B) : Prop where
  unions (i : C) : PreservesUnions Set.univ (F i)
  meets (i : C) : PreservesInter Set.univ (F i)
  restrict {i j : C} (f : j ⟶ i) (Q : Set (B.obj (op i))) (x : A.obj (op i)) :
    x ∈ F i Q → A.map f.op x ∈ F j (B.map f.op '' Q)
  domain {i : C} (x : A.obj (op i)) :
    ∃ s : Sieve i, D.Open s ∧ ∀ ⦃j : C⦄ (f : j ⟶ i), s f ↔ A.map f.op x ∈ F j Set.univ

/-- A partial map acts by taking inverse images at each stage. -/
def stageMay (p : D.Map A B) : Stages A B := fun i => may (p.val i)

/-- An extension must agree with the given transformer on every admissible test. -/
def Extends (F : Stages A B) (t : Answer (D.tests B) → Answer (D.tests A)) : Prop :=
  ∀ q i, F i (slice q.val i) = slice (t q).val i

end Silmaril.SSA.AssertionSigma.Dominance
