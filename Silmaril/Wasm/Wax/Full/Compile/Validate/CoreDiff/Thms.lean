module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CoreDiff.Defs

public section

/-! # What each differential class means

These theorems characterize the classes of `coreDiff`. They state no agreement between
the validators.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem compareCore_not_excluded (v : ModVerdict) (b : Bool) (r : Bridge.NonRep) :
    compareCore v b ≠ .excluded r := by
  cases v <;> cases b <;> simp [compareCore]

/-- Excluded exactly when the bridge does not project the module. -/
theorem coreDiff_excluded_iff {t : Target.Module} {r : Bridge.NonRep} :
    coreDiff t = .excluded r ↔ Bridge.toCoreModule t = .error r := by
  unfold coreDiff
  split <;> simp_all [compareCore_not_excluded]

theorem coreDiff_ok {t : Target.Module} {d : DiffClass} (h : coreDiff t = d)
    (hd : ∀ r, d ≠ .excluded r) : ∃ c l, Bridge.toCoreModule t = .ok (c, l) ∧
      compareCore (checkModule t false) (Validation.validate? c).isSome = d := by
  unfold coreDiff at h
  split at h
  · exact absurd h.symm (hd _)
  · exact ⟨_, _, ‹_›, h⟩

/-- `agreeValid`: T5 accepts, and the projection is a valid Core module. -/
theorem coreDiff_agreeValid {t : Target.Module} (h : coreDiff t = .agreeValid) :
    checkModule t false = .ok ∧ ∃ c l, Bridge.toCoreModule t = .ok (c, l) ∧
      Validation.ModuleValid c := by
  obtain ⟨c, l, hc, h⟩ := coreDiff_ok h (by simp)
  cases hv : checkModule t false <;> cases hs : (Validation.validate? c).isSome <;>
    simp_all [compareCore]
  exact Validation.validate_sound hs

/-- `agreeInvalid`: T5 rejects (`invalid`), and the certified validator rejects the
projection. -/
theorem coreDiff_agreeInvalid {t : Target.Module} (h : coreDiff t = .agreeInvalid) :
    (∃ msg, checkModule t false = .invalid msg) ∧ ∃ c l, Bridge.toCoreModule t = .ok (c, l) ∧
      Validation.validate? c = none := by
  obtain ⟨c, l, hc, h⟩ := coreDiff_ok h (by simp)
  cases hv : checkModule t false <;> cases hs : (Validation.validate? c).isSome <;>
    simp_all [compareCore]

end Silmaril.Wasm.Wax.Full.Validate
