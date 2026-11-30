module

public import Silmaril.Logic.FiniteSpectrum.Defs

import Mathlib.Basic.Finite.Sum
import Mathlib.Order.CompleteLattice.Finset
import Silmaril.Proofs.Logic.FiniteSpectrum.Basic

public section

namespace Silmaril.Proofs.Logic.FiniteSpectrum

open FirstOrder Silmaril.Logic.FiniteSpectrum
open scoped FirstOrder

private theorem realize_onSentence_reduct {L K : Language} (f : L →ᴸ K)
    {M : Type*} [K.Structure M] (φ : L.Sentence) :
    M ⊨ f.onSentence φ ↔ @Language.Sentence.Realize L M (f.reduct M) φ := by
  let _ := f.reduct M
  exact Language.LHom.realize_onSentence M f φ

@[instance_reducible]
private def arbitraryStructure (L : Language) {M : Type*} (a : M) : L.Structure M where
  funMap _ _ := a
  RelMap _ _ := False

theorem spectrum_unionSentence {L K : Language} (φ : L.Sentence) (ψ : K.Sentence) :
    spectrum (unionSentence φ ψ) = spectrum φ ∪ spectrum ψ := by
  let inl : L →ᴸ L.sum K := Language.LHom.sumInl
  let inr : K →ᴸ L.sum K := Language.LHom.sumInr
  ext n
  constructor
  · rintro ⟨hn, S, hS⟩
    let _ := S
    rcases (Language.Sentence.realize_sup (Fin n)).mp hS with h | h
    · exact Or.inl ⟨hn, inl.reduct _, (realize_onSentence_reduct inl φ).mp h⟩
    · exact Or.inr ⟨hn, inr.reduct _, (realize_onSentence_reduct inr ψ).mp h⟩
  · rintro (⟨hn, A, hA⟩ | ⟨hn, B, hB⟩)
    · let _ := A
      let _ := arbitraryStructure K (⟨0, hn⟩ : Fin n)
      exact ⟨hn, Language.sumStructure L K _, (Language.Sentence.realize_sup _).mpr
        (Or.inl ((Language.LHom.realize_onSentence _ inl φ).mpr hA))⟩
    · let _ := arbitraryStructure L (⟨0, hn⟩ : Fin n)
      let _ := B
      exact ⟨hn, Language.sumStructure L K _, (Language.Sentence.realize_sup _).mpr
        (Or.inr ((Language.LHom.realize_onSentence _ inr ψ).mpr hB))⟩

theorem spectrum_interSentence {L K : Language} (φ : L.Sentence) (ψ : K.Sentence) :
    spectrum (interSentence φ ψ) = spectrum φ ∩ spectrum ψ := by
  let inl : L →ᴸ L.sum K := Language.LHom.sumInl
  let inr : K →ᴸ L.sum K := Language.LHom.sumInr
  ext n
  constructor
  · rintro ⟨hn, S, hS⟩
    let _ := S
    obtain ⟨hφ, hψ⟩ := (Language.Sentence.realize_inf (Fin n)).mp hS
    exact ⟨⟨hn, inl.reduct _, (realize_onSentence_reduct inl φ).mp hφ⟩,
      ⟨hn, inr.reduct _, (realize_onSentence_reduct inr ψ).mp hψ⟩⟩
  · rintro ⟨⟨hn, A, hA⟩, ⟨_, B, hB⟩⟩
    let _ := A
    let _ := B
    exact ⟨hn, Language.sumStructure L K _, (Language.Sentence.realize_inf _).mpr
      ⟨(Language.LHom.realize_onSentence _ inl φ).mpr hA, (Language.LHom.realize_onSentence _ inr ψ).mpr hB⟩⟩

private theorem finite_sum_symbols (L K : Language) [Finite L.Symbols] [Finite K.Symbols] :
    Finite (L.sum K).Symbols :=
  Finite.of_equiv (L.Symbols ⊕ K.Symbols)
    (((Equiv.sumCongr (Equiv.sigmaSumDistrib L.Functions K.Functions)
      (Equiv.sigmaSumDistrib L.Relations K.Relations)).trans (Equiv.sumSumSumComm _ _ _ _)).symm)

theorem isSpectrum_empty : IsSpectrum ∅ := by
  refine ⟨Language.empty, finite_empty_symbols, ⊥, ?_⟩
  ext n
  exact ⟨fun ⟨_, S, h⟩ => @Language.Sentence.not_realize_bot _ _ S h, False.elim⟩

theorem isSpectrum_positiveSizes : IsSpectrum positiveSizes := by
  refine ⟨Language.empty, finite_empty_symbols, ⊤, ?_⟩
  ext n
  exact ⟨fun h => h.1, fun hn =>
    ⟨hn, Language.emptyStructure, @Language.Sentence.realize_top _ _ Language.emptyStructure⟩⟩

theorem isSpectrum_union {s t : Set ℕ} (hs : IsSpectrum s) (ht : IsSpectrum t) :
    IsSpectrum (s ∪ t) := by
  obtain ⟨L, _, φ, rfl⟩ := hs
  obtain ⟨K, _, ψ, rfl⟩ := ht
  exact ⟨L.sum K, finite_sum_symbols L K, unionSentence φ ψ, spectrum_unionSentence φ ψ⟩

theorem isSpectrum_inter {s t : Set ℕ} (hs : IsSpectrum s) (ht : IsSpectrum t) :
    IsSpectrum (s ∩ t) := by
  obtain ⟨L, _, φ, rfl⟩ := hs
  obtain ⟨K, _, ψ, rfl⟩ := ht
  exact ⟨L.sum K, finite_sum_symbols L K, interSentence φ ψ, spectrum_interSentence φ ψ⟩

theorem isSpectrum_biUnion {ι : Type*} (t : Finset ι) (s : ι → Set ℕ)
    (h : ∀ i ∈ t, IsSpectrum (s i)) : IsSpectrum (⋃ i ∈ t, s i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isSpectrum_empty
  | insert i t _ ih =>
    rw [Finset.set_biUnion_insert]
    exact isSpectrum_union (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isSpectrum_biInter {ι : Type*} (t : Finset ι) (s : ι → Set ℕ)
    (h : ∀ i ∈ t, IsSpectrum (s i)) : IsSpectrum (positiveSizes ∩ ⋂ i ∈ t, s i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isSpectrum_positiveSizes
  | insert i t _ ih =>
    rw [Finset.set_biInter_insert, ← Set.inter_assoc, Set.inter_comm positiveSizes, Set.inter_assoc]
    exact isSpectrum_inter (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isSpectrum_finite_iUnion {ι : Type*} [Finite ι] (s : ι → Set ℕ)
    (h : ∀ i, IsSpectrum (s i)) : IsSpectrum (⋃ i, s i) := by
  let _ := Fintype.ofFinite ι
  simpa using isSpectrum_biUnion Finset.univ s (fun i _ => h i)

theorem isSpectrum_finite_iInter {ι : Type*} [Finite ι] (s : ι → Set ℕ)
    (h : ∀ i, IsSpectrum (s i)) : IsSpectrum (positiveSizes ∩ ⋂ i, s i) := by
  let _ := Fintype.ofFinite ι
  simpa using isSpectrum_biInter Finset.univ s (fun i _ => h i)

theorem isSpectrum_finite_iInter_of_nonempty {ι : Type*} [Finite ι] [Nonempty ι]
    (s : ι → Set ℕ) (h : ∀ i, IsSpectrum (s i)) : IsSpectrum (⋂ i, s i) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨L, _, φ, hφ⟩ := h i
  have hpositive : (⋂ j, s j) ⊆ positiveSizes := by
    intro n hn
    have hi := Set.mem_iInter.mp hn i
    rw [← hφ] at hi
    exact hi.1
  simpa only [Set.inter_eq_right.mpr hpositive] using isSpectrum_finite_iInter s h

end Silmaril.Proofs.Logic.FiniteSpectrum
