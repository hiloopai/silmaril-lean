module

public import Silmaril.Formats.Compression.Lossless.Analysis.Law.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Law

/-! Laws of the finite ratio distribution. Pushforward keeps total weight.
Failure mass is exactly the law's mass where the encoder fails. A `ratio`
outcome comes from an encoding the relation admits, and under `AllWithin` that
encoding is within the bound. Mathlib-free. -/

public section

namespace Silmaril.Formats.Compression.Lossless.Analysis

universe u v

variable {α : Type u} {β : Type v}

/-- Pushforward keeps total weight. -/
theorem Law.total_map (f : α → β) (law : Law α) : (law.map f).total = law.total := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Law.total_map

/-- Mass of a pushforward is mass of the preimage. -/
theorem Law.mass_map (f : α → β) (law : Law α) (P : β → Prop) [DecidablePred P] :
    (law.map f).mass P = law.mass (fun x => P (f x)) := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Law.mass_map

/-- Total weight splits along any decidable predicate. -/
theorem Law.total_eq_mass_add (law : Law α) (P : α → Prop) [DecidablePred P] :
    law.total = law.mass P + law.mass (fun x => ¬ P x) := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Law.total_eq_mass_add

/-- Failure is exactly encoder failure. -/
theorem outcome_failed_iff (enc : α → Option Bytes) (measure : α → Nat) (x : α) :
    outcome enc measure x = .failed ↔ enc x = none := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Law.outcome_failed_iff

/-- Zero measure is exactly success on a plaintext of measure zero. -/
theorem outcome_zeroMeasure_iff (enc : α → Option Bytes) (measure : α → Nat) (x : α) :
    outcome enc measure x = .zeroMeasure ↔ (enc x).isSome ∧ measure x = 0 := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Law.outcome_zeroMeasure_iff

/-- The ratio distribution keeps total weight. -/
theorem total_ratioLaw (enc : α → Option Bytes) (measure : α → Nat) (law : Law α) :
    (ratioLaw enc measure law).total = law.total := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Law.total_ratioLaw

/-- Failure mass is the law's mass where the encoder fails. -/
theorem mass_failed (enc : α → Option Bytes) (measure : α → Nat) (law : Law α) :
    (ratioLaw enc measure law).mass (· = .failed) = law.mass (fun x => enc x = none) := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Law.mass_failed

/-- A `ratio` outcome of a sound encoder comes from an admitted encoding with that ratio. -/
theorem ratio_sound {R : Rel α} {enc : α → Option Bytes} (sound : EncoderSound R enc)
    {measure : α → Nat} {x : α} {r : Rat} (h : outcome enc measure x = .ratio r) :
    ∃ stored, R stored x ∧ ratio measure stored x = some r := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Law.ratio_sound <;> assumption

/-- Under `AllWithin`, a scoped `ratio` outcome of a sound encoder is within the bound. -/
theorem within_of_ratio {R : Rel α} {enc : α → Option Bytes} (sound : EncoderSound R enc)
    {measure : α → Nat} {scope : α → Prop} {p q : Nat} (all : AllWithin R measure scope p q)
    {x : α} (hx : scope x) {r : Rat} (h : outcome enc measure x = .ratio r) :
    ∃ stored, enc x = some stored ∧ ratio measure stored x = some r ∧ Within measure p q stored x := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Law.within_of_ratio <;> assumption

end Silmaril.Formats.Compression.Lossless.Analysis
