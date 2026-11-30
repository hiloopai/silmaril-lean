module

import Silmaril.Computability.HaltingSpectrum.Thms
import Mathlib.Computability.Halting

namespace Silmaril.Computability.HaltingSpectrum

open Nat.Partrec (Code)

example : IsSpectrum Set.univ :=
  ⟨Code.const 0, Set.ext fun n => by simp [spectrum]⟩

example : IsSpectrum ∅ := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp Nat.Partrec.none
  exact ⟨c, Set.ext fun n => by simp [spectrum, hc]⟩

example : (specialize Code.succ 6).eval 0 = Part.some 7 := by
  rw [eval_specialize]
  rfl

private def blankHaltingIndices : Set Nat :=
  blankSpectrum (Denumerable.ofNat Code)

example : IsSpectrum blankHaltingIndices :=
  (isSpectrum_iff_isBlankSpectrum _).mpr ⟨_, Computable.ofNat Code, rfl⟩

example : ¬IsSpectrum blankHaltingIndicesᶜ := by
  intro hs
  have hre := (isSpectrum_iff_re _).mp hs
  apply ComputablePred.halting_problem_not_re 0
  have h : REPred (fun c : Code => Encodable.encode c ∈ blankHaltingIndicesᶜ) :=
    Partrec.comp hre Computable.encode
  exact h.of_eq fun c => by
    change ¬ ((Denumerable.ofNat Code (Encodable.encode c)).eval 0).Dom ↔ ¬ (c.eval 0).Dom
    rw [Denumerable.ofNat_encode]

-- An adapter can prove its termination predicate equivalent to the code semantics.
example (s : Set Nat) :
    ModelSpectrum (fun (c : Code) n => ∃ fuel v, v ∈ c.evaln fuel n) s ↔ REPred (· ∈ s) := by
  have exactEval (c : Code) (n : Nat) :
      (∃ fuel v, v ∈ c.evaln fuel n) ↔ (c.eval n).Dom := by
    rw [Part.dom_iff_mem]
    exact ⟨fun ⟨_, v, h⟩ => ⟨v, Code.evaln_sound h⟩,
      fun ⟨v, h⟩ => let ⟨fuel, hv⟩ := Code.evaln_complete.mp h; ⟨fuel, v, hv⟩⟩
  exact modelSpectrum_iff_re _ (fun c => ⟨c, exactEval c⟩)
    (fun c => ⟨c, fun n => (exactEval c n).symm⟩) s

end Silmaril.Computability.HaltingSpectrum
