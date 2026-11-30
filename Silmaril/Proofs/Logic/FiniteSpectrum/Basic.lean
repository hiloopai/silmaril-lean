module

public import Silmaril.Logic.FiniteSpectrum.Defs

public import Mathlib.SetTheory.Cardinal.NatCard

public section

namespace Silmaril.Proofs.Logic.FiniteSpectrum

open FirstOrder Silmaril.Logic.FiniteSpectrum
open scoped FirstOrder

theorem realize_iff_of_iso {L : Language} {M N : Type*} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) (φ : L.Sentence) : M ⊨ φ ↔ N ⊨ φ :=
  Language.StrongHomClass.realize_sentence e φ

theorem mem_spectrum_iff_exists_structure {L : Language} (φ : L.Sentence)
    (M : Type*) [Finite M] (n : ℕ) (hcard : Nat.card M = n) :
    n ∈ spectrum φ ↔ 0 < n ∧ ∃ S : L.Structure M, @Language.Sentence.Realize L M S φ := by
  let e := Finite.equivFinOfCardEq hcard
  constructor
  · rintro ⟨hn, S, hS⟩
    let _ := S
    let T : L.Structure M := e.symm.inducedStructure
    exact ⟨hn, T, (realize_iff_of_iso e.symm.inducedStructureEquiv φ).mp hS⟩
  · rintro ⟨hn, S, hS⟩
    let _ := S
    let T : L.Structure (Fin n) := e.inducedStructure
    exact ⟨hn, T, (realize_iff_of_iso e.inducedStructureEquiv φ).mp hS⟩

universe w in
theorem mem_spectrum_iff_exists_finite_model {L : Language} (φ : L.Sentence) (n : ℕ) :
    n ∈ spectrum φ ↔
      ∃ (M : Type w) (_ : Finite M) (_ : Nonempty M) (S : L.Structure M),
        Nat.card M = n ∧ @Language.Sentence.Realize L M S φ := by
  constructor
  · intro h
    let M := ULift.{w} (Fin n)
    have hcard : Nat.card M = n := (Nat.card_congr Equiv.ulift).trans (Nat.card_fin n)
    obtain ⟨hn, S, hS⟩ := (mem_spectrum_iff_exists_structure φ M n hcard).mp h
    exact ⟨M, inferInstance, ⟨ULift.up ⟨0, hn⟩⟩, S, hcard, hS⟩
  · rintro ⟨M, hfinite, hnonempty, S, hcard, hS⟩
    exact (mem_spectrum_iff_exists_structure φ M n hcard).mpr ⟨hcard ▸ Nat.card_pos, S, hS⟩

theorem finite_empty_symbols : Finite Language.empty.Symbols :=
  Finite.of_injective (fun _ => ()) (fun a _ _ => by
    rcases a with ⟨_, a⟩ | ⟨_, a⟩ <;> exact a.elim)

end Silmaril.Proofs.Logic.FiniteSpectrum
