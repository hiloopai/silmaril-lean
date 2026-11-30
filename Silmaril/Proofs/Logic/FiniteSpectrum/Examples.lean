module

public import Silmaril.Logic.FiniteSpectrum.Defs

import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Nat.Even
import Silmaril.Proofs.Logic.FiniteSpectrum.Basic

public section

namespace Silmaril.Proofs.Logic.FiniteSpectrum

open FirstOrder Silmaril.Logic.FiniteSpectrum
open scoped FirstOrder

theorem spectrum_exactly (k : ℕ) : spectrum (exactly k) = positiveSizes ∩ {k} := by
  ext n
  have h (S : Language.empty.Structure (Fin n)) :
      @Language.Sentence.Realize _ _ S (exactly k) ↔ n = k := by
    let _ := S
    simp only [exactly, Language.Sentence.realize_inf, Language.Sentence.realize_not,
      Language.Sentence.realize_cardGe, Cardinal.mk_fin, Nat.cast_le]
    omega
  exact ⟨fun ⟨hn, S, hS⟩ => ⟨hn, (h S).mp hS⟩,
    fun ⟨hn, hk⟩ => ⟨hn, Language.emptyStructure, (h Language.emptyStructure).mpr hk⟩⟩

theorem isSpectrum_exactly (k : ℕ) : IsSpectrum (positiveSizes ∩ {k}) :=
  ⟨Language.empty, finite_empty_symbols, exactly k, spectrum_exactly k⟩

private def pairingMap (M : Type*) [pairingLanguage.Structure M] (x : M) : M :=
  Language.Structure.funMap pairingFunction ![x]

private theorem realize_pairingSentence (M : Type*) [pairingLanguage.Structure M] :
    M ⊨ pairingSentence ↔
      Function.Involutive (pairingMap M) ∧ ∀ x, pairingMap M x ≠ x := by
  simp [pairingSentence, Language.Sentence.Realize, Language.Formula.Realize, pairingMap,
    Function.Involutive, forall_and, Fin.snoc_zero]

private theorem even_card_of_involution {M : Type*} [LinearOrder M] [Finite M] (f : M → M)
    (hf : Function.Involutive f) (hne : ∀ x, f x ≠ x) : Even (Nat.card M) := by
  let lower := fun x => x < f x
  let swap : {x // lower x} ≃ {x // ¬ lower x} :=
    { toFun := fun x => ⟨f x, by
        change ¬ f x < f (f x)
        rw [hf x]
        exact not_lt_of_gt x.property⟩
      invFun := fun x => ⟨f x, by
        have hx : f x < x := lt_of_le_of_ne (le_of_not_gt x.property) (hne x)
        show f x < f (f x)
        rwa [hf x]⟩
      left_inv := fun x => Subtype.ext (hf x)
      right_inv := fun x => Subtype.ext (hf x) }
  rw [← Nat.card_congr (Equiv.sumCompl lower), Nat.card_sum, ← Nat.card_congr swap]
  exact ⟨_, rfl⟩

theorem spectrum_pairingSentence : spectrum pairingSentence = positiveSizes ∩ {n | Even n} := by
  ext n
  constructor
  · rintro ⟨hn, S, hS⟩
    let _ := S
    obtain ⟨hf, hne⟩ := (realize_pairingSentence (Fin n)).mp hS
    refine ⟨hn, ?_⟩
    simpa only [Set.mem_ofPred_eq, Nat.card_fin] using even_card_of_involution (pairingMap _) hf hne
  · rintro ⟨hn, k, hk⟩
    let M := Bool × Fin k
    have hcard : Nat.card M = n := by
      rw [hk]
      simp [M, two_mul]
    let flip (x : M) : M := (!x.1, x.2)
    let S : pairingLanguage.Structure M :=
      { funMap := fun f xs => flip (xs (Fin.cast f.down.symm 0))
        RelMap := fun r _ => r.elim }
    refine (mem_spectrum_iff_exists_structure pairingSentence M n hcard).mpr ⟨hn, S, ?_⟩
    apply (realize_pairingSentence M).mpr
    have hflip (x : M) : pairingMap M x = flip x := rfl
    refine ⟨?_, ?_⟩
    · intro x
      simp [hflip, flip]
    · rintro ⟨b, i⟩ h
      rw [hflip] at h
      have hb : (!b) = b := congrArg Prod.fst h
      cases b <;> cases hb

private theorem finite_pairing_symbols : Finite pairingLanguage.Symbols := by
  apply Finite.of_injective (fun _ : pairingLanguage.Symbols => ())
  intro a b _
  rcases a with ⟨a, ⟨ha⟩⟩ | ⟨_, a⟩
  · rcases b with ⟨b, ⟨hb⟩⟩ | ⟨_, b⟩
    · cases ha
      cases hb
      rfl
    · exact b.elim
  · exact a.elim

theorem isSpectrum_positiveEven : IsSpectrum (positiveSizes ∩ {n | Even n}) :=
  ⟨pairingLanguage, finite_pairing_symbols, pairingSentence, spectrum_pairingSentence⟩

end Silmaril.Proofs.Logic.FiniteSpectrum
