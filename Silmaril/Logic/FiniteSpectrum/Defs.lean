module

public import Mathlib.ModelTheory.Semantics

@[expose] public section

/-!
# First-order finite-model spectra

The spectrum of a single-sorted first-order sentence with equality is the set of
positive natural numbers that occur as sizes of its models. We use one carrier
`Fin n` at each positive size. Theorems in `Thms` relate this presentation to
arbitrary finite carriers.

`spectrum` works in any Mathlib language. `IsSpectrum` requires a sentence in
a finite signature, with the symbols of all arities counted together.

Reference: `durand-jones-makowsky-more-2009-spectrum` in `references.bib`, §1.
-/

namespace Silmaril.Logic.FiniteSpectrum

open FirstOrder

/-- The set of all allowed carrier sizes, including the empty intersection of spectra. -/
def positiveSizes : Set ℕ := {n | 0 < n}

/-- The positive cardinalities of finite models of a first-order sentence. -/
def spectrum {L : Language} (φ : L.Sentence) : Set ℕ :=
  {n | 0 < n ∧ ∃ M : L.Structure (Fin n), @Language.Sentence.Realize L (Fin n) M φ}

/-- A standard first-order spectrum, witnessed by a sentence in a finite signature. -/
def IsSpectrum (s : Set ℕ) : Prop :=
  ∃ (L : Language.{0, 0}) (_ : Finite L.Symbols) (φ : L.Sentence), spectrum φ = s

/-- Disjunction after embedding the two signatures as disjoint summands. -/
def unionSentence {L K : Language} (φ : L.Sentence) (ψ : K.Sentence) :
    (L.sum K).Sentence :=
  Language.LHom.sumInl.onSentence φ ⊔ Language.LHom.sumInr.onSentence ψ

/-- Conjunction after embedding the two signatures as disjoint summands. -/
def interSentence {L K : Language} (φ : L.Sentence) (ψ : K.Sentence) :
    (L.sum K).Sentence :=
  Language.LHom.sumInl.onSentence φ ⊓ Language.LHom.sumInr.onSentence ψ

/-- An equality-only sentence asserting that the carrier has exactly `k` elements. -/
def exactly (k : ℕ) : Language.empty.Sentence :=
  Language.Sentence.cardGe _ k ⊓ (Language.Sentence.cardGe _ (k + 1)).not

/-- The signature with one unary function symbol and no relations. -/
def pairingLanguage : Language.{0, 0} where
  Functions n := PLift (n = 1)
  Relations _ := Empty

/-- The unary function symbol of `pairingLanguage`. -/
def pairingFunction : pairingLanguage.Functions 1 := ⟨rfl⟩

/-- The pairing function is an involution with no fixed points. -/
def pairingSentence : pairingLanguage.Sentence :=
  let x : pairingLanguage.Term (Empty ⊕ Fin 1) := .var (.inr 0)
  let fx := pairingFunction.apply₁ x
  ((pairingFunction.apply₁ fx).bdEqual x ⊓ (fx.bdEqual x).not).all

end Silmaril.Logic.FiniteSpectrum
