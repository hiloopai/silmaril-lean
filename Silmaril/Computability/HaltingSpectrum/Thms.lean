module

public import Silmaril.Computability.HaltingSpectrum.Defs
import Silmaril.Proofs.Computability.HaltingSpectrum.Characterization

public section

namespace Silmaril.Computability.HaltingSpectrum

open Nat.Partrec (Code)

theorem isSpectrum_iff_re (s : Set Nat) : IsSpectrum s ↔ REPred (· ∈ s) :=
  Proofs.Computability.HaltingSpectrum.isSpectrum_iff_re s

/-- Post's theorem in terms of halting spectra and a computable indicator. -/
theorem computablePred_iff_spectra (s : Set Nat) :
    ComputablePred (· ∈ s) ↔ IsSpectrum s ∧ IsSpectrum sᶜ := by
  rw [isSpectrum_iff_re, isSpectrum_iff_re]
  exact ComputablePred.computable_iff_re_compl_re'

theorem computable_specialize (c : Code) : Computable (specialize c) :=
  Proofs.Computability.HaltingSpectrum.computable_specialize c

theorem eval_specialize (c : Code) (n input : Nat) :
    (specialize c n).eval input = c.eval n :=
  Proofs.Computability.HaltingSpectrum.eval_specialize c n input

/-- A single code runs the generated blank-input code and returns the same partial result. -/
theorem exists_code_eval_family (family : Nat → Code) (h : Computable family) :
    ∃ c : Code, ∀ n, c.eval n = (family n).eval 0 :=
  Proofs.Computability.HaltingSpectrum.exists_code_eval_family family h

theorem isSpectrum_iff_isBlankSpectrum (s : Set Nat) : IsSpectrum s ↔ IsBlankSpectrum s :=
  Proofs.Computability.HaltingSpectrum.isSpectrum_iff_isBlankSpectrum s

/-- Transfer a spectrum along a program translation that preserves and reflects termination. -/
theorem ModelSpectrum.transfer {Source Target : Type*}
    {source : Source → Nat → Prop} {target : Target → Nat → Prop} {s : Set Nat}
    (h : ModelSpectrum source s) (translate : ∀ p, ∃ q, ∀ n, source p n ↔ target q n) :
    ModelSpectrum target s := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, hq⟩ := translate p
  exact ⟨q, Set.ext fun n => (hq n).symm⟩

/-- The two translation obligations give the exact spectrum characterization for a model. -/
theorem modelSpectrum_iff_re {Program : Type*} (halts : Program → Nat → Prop)
    (toCode : ∀ p, ∃ c : Code, ∀ n, halts p n ↔ (c.eval n).Dom)
    (fromCode : ∀ c : Code, ∃ p, ∀ n, (c.eval n).Dom ↔ halts p n)
    (s : Set Nat) : ModelSpectrum halts s ↔ REPred (· ∈ s) := by
  rw [← isSpectrum_iff_re]
  exact ⟨fun h => h.transfer toCode, fun h => ModelSpectrum.transfer h fromCode⟩

end Silmaril.Computability.HaltingSpectrum
