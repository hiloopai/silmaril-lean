module

public import Silmaril.SSA.AssertionSigma.Presheaf.Defs
import Silmaril.Proofs.SSA.AssertionSigma.Presheaf

/-! # Answers valued in a presheaf dominance -/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma.Dominance

open CategoryTheory Opposite

universe u

variable {C : Type u} [SmallCategory C] {D : Dominance C} {A B : PSh C}

theorem holds_injective : Function.Injective (holds (D := D) (A := A)) :=
  Proofs.holds_injective

/-- The set of global sections of the answer exponential, presented as
maps to Σ, is the external family of tests on generalized elements. -/
noncomputable def answerEquiv (D : Dominance C) (A : PSh C) :
    (A ⟶ D.sigma) ≃ Answer (D.tests A) :=
  ((Iso.homCongr (Iso.refl A) D.liftingOne.symm).trans (D.liftEquiv A (one C)).symm).trans
    (Equiv.ofInjective holds holds_injective)

theorem holds_comp (p : D.Map A B) (q : D.Map B (one C)) :
    holds (p.comp q) = may (outcomes p) (holds q) :=
  Proofs.holds_comp p q

/-- Each Kleisli arrow produces a may-transformer of admissible tests. -/
theorem observable (p : D.Map A B) : Observable (D.tests A) (D.tests B) (outcomes p) :=
  fun _ ⟨q, e⟩ => ⟨p.comp q, (holds_comp p q).trans (congrArg _ e)⟩

theorem inter_mem {P Q : Set (Points A)} (p : P ∈ D.tests A) (q : Q ∈ D.tests A) :
    P ∩ Q ∈ D.tests A :=
  Proofs.inter_mem p q

theorem observable_guard (p : D.Map A B) {P : Set (Points A)} (h : P ∈ D.tests A) :
    Observable (D.tests A) (D.tests B) (guard P (outcomes p)) :=
  fun _ q => by rw [may_guard]; exact inter_mem h (observable p _ q)

/-- In particular, apply §7 induction with R equal to the observations of any presheaf A. -/
instance [HasIteration D] : ChainClosed (D.tests A) := Proofs.chainClosed

/-- The truth-only dominance on any nonempty site cannot model an undefined domain. -/
theorem total_not_iterable (i : C) : ¬ HasIteration (total C) :=
  fun h => bot_ne_top (show (⊥ : Sieve i) = ⊤ from h.empty i)

end Silmaril.SSA.AssertionSigma.Dominance
