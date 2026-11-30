module

public import Silmaril.Logic.FiniteSpectrum.Defs
public import Mathlib.SetTheory.Cardinal.NatCard

import Silmaril.Proofs.Logic.FiniteSpectrum.Basic
import Silmaril.Proofs.Logic.FiniteSpectrum.Closure
import Silmaril.Proofs.Logic.FiniteSpectrum.Examples

public section

namespace Silmaril.Logic.FiniteSpectrum

open FirstOrder
open scoped FirstOrder
universe w

/-- Isomorphic structures satisfy the same sentences. -/
theorem realize_iff_of_iso {L : Language} {M N : Type*} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) (φ : L.Sentence) : M ⊨ φ ↔ N ⊨ φ :=
  Proofs.Logic.FiniteSpectrum.realize_iff_of_iso e φ

/-- Any finite carrier of size `n` may be used to test spectrum membership. -/
theorem mem_spectrum_iff_exists_structure {L : Language} (φ : L.Sentence)
    (M : Type*) [Finite M] (n : ℕ) (hcard : Nat.card M = n) :
    n ∈ spectrum φ ↔ 0 < n ∧ ∃ S : L.Structure M, @Language.Sentence.Realize L M S φ :=
  Proofs.Logic.FiniteSpectrum.mem_spectrum_iff_exists_structure φ M n hcard

/-- The canonical-carrier spectrum agrees with the usual definition by finite nonempty models. -/
theorem mem_spectrum_iff_exists_finite_model {L : Language} (φ : L.Sentence) (n : ℕ) :
    n ∈ spectrum φ ↔
      ∃ (M : Type w) (_ : Finite M) (_ : Nonempty M) (S : L.Structure M),
        Nat.card M = n ∧ @Language.Sentence.Realize L M S φ :=
  Proofs.Logic.FiniteSpectrum.mem_spectrum_iff_exists_finite_model φ n

/-- Every spectrum is a subset of the positive sizes. -/
theorem spectrum_subset_positiveSizes {L : Language} (φ : L.Sentence) :
    spectrum φ ⊆ positiveSizes := fun _ h => h.1

/-- Disjunction over the sum signature realizes the union of the two spectra. -/
theorem spectrum_unionSentence {L K : Language} (φ : L.Sentence) (ψ : K.Sentence) :
    spectrum (unionSentence φ ψ) = spectrum φ ∪ spectrum ψ :=
  Proofs.Logic.FiniteSpectrum.spectrum_unionSentence φ ψ

/-- Conjunction over the sum signature realizes the intersection of the two spectra. -/
theorem spectrum_interSentence {L K : Language} (φ : L.Sentence) (ψ : K.Sentence) :
    spectrum (interSentence φ ψ) = spectrum φ ∩ spectrum ψ :=
  Proofs.Logic.FiniteSpectrum.spectrum_interSentence φ ψ

/-- Falsity in the empty signature has empty spectrum. -/
theorem isSpectrum_empty : IsSpectrum ∅ :=
  Proofs.Logic.FiniteSpectrum.isSpectrum_empty

/-- Truth in the empty signature has spectrum consisting of all positive sizes. -/
theorem isSpectrum_positiveSizes : IsSpectrum positiveSizes :=
  Proofs.Logic.FiniteSpectrum.isSpectrum_positiveSizes

/-- The union of two first-order spectra is a first-order spectrum. -/
theorem isSpectrum_union {s t : Set ℕ} (hs : IsSpectrum s) (ht : IsSpectrum t) :
    IsSpectrum (s ∪ t) :=
  Proofs.Logic.FiniteSpectrum.isSpectrum_union hs ht

/-- The intersection of two first-order spectra is a first-order spectrum. -/
theorem isSpectrum_inter {s t : Set ℕ} (hs : IsSpectrum s) (ht : IsSpectrum t) :
    IsSpectrum (s ∩ t) :=
  Proofs.Logic.FiniteSpectrum.isSpectrum_inter hs ht

/-- Closure under unions indexed by a finite set of indices. -/
theorem isSpectrum_biUnion {ι : Type*} (t : Finset ι) (s : ι → Set ℕ)
    (h : ∀ i ∈ t, IsSpectrum (s i)) : IsSpectrum (⋃ i ∈ t, s i) :=
  Proofs.Logic.FiniteSpectrum.isSpectrum_biUnion t s h

/-- Closure under intersections indexed by a finite set of indices, relative to positive sizes. -/
theorem isSpectrum_biInter {ι : Type*} (t : Finset ι) (s : ι → Set ℕ)
    (h : ∀ i ∈ t, IsSpectrum (s i)) : IsSpectrum (positiveSizes ∩ ⋂ i ∈ t, s i) :=
  Proofs.Logic.FiniteSpectrum.isSpectrum_biInter t s h

/-- Closure under unions indexed by a finite type, including an empty index type. -/
theorem isSpectrum_finite_iUnion {ι : Type*} [Finite ι] (s : ι → Set ℕ)
    (h : ∀ i, IsSpectrum (s i)) : IsSpectrum (⋃ i, s i) :=
  Proofs.Logic.FiniteSpectrum.isSpectrum_finite_iUnion s h

/-- Closure under intersections indexed by a finite type, relative to positive sizes. -/
theorem isSpectrum_finite_iInter {ι : Type*} [Finite ι] (s : ι → Set ℕ)
    (h : ∀ i, IsSpectrum (s i)) : IsSpectrum (positiveSizes ∩ ⋂ i, s i) :=
  Proofs.Logic.FiniteSpectrum.isSpectrum_finite_iInter s h

/-- A nonempty finite family of spectra has a first-order spectrum as its intersection. -/
theorem isSpectrum_finite_iInter_of_nonempty {ι : Type*} [Finite ι] [Nonempty ι]
    (s : ι → Set ℕ) (h : ∀ i, IsSpectrum (s i)) : IsSpectrum (⋂ i, s i) :=
  Proofs.Logic.FiniteSpectrum.isSpectrum_finite_iInter_of_nonempty s h

/-- The exact-cardinality sentence realizes just its specified size when that size is positive. -/
theorem spectrum_exactly (k : ℕ) : spectrum (exactly k) = positiveSizes ∩ {k} :=
  Proofs.Logic.FiniteSpectrum.spectrum_exactly k

/-- Every positive singleton is a first-order spectrum. -/
theorem isSpectrum_exactly (k : ℕ) : IsSpectrum (positiveSizes ∩ {k}) :=
  Proofs.Logic.FiniteSpectrum.isSpectrum_exactly k

/-- A fixed-point-free involution exists on a positive finite carrier exactly at even sizes. -/
theorem spectrum_pairingSentence : spectrum pairingSentence = positiveSizes ∩ {n | Even n} :=
  Proofs.Logic.FiniteSpectrum.spectrum_pairingSentence

/-- The set of positive even sizes is a first-order spectrum. -/
theorem isSpectrum_positiveEven : IsSpectrum (positiveSizes ∩ {n | Even n}) :=
  Proofs.Logic.FiniteSpectrum.isSpectrum_positiveEven

end Silmaril.Logic.FiniteSpectrum
