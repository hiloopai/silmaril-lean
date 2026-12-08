module

public import Silmaril.Formats.Compression.Lossless.Analysis.Compare.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Compare

/-! Comparison laws. Swapping the codecs swaps the verdict. Both comparison laws
keep total weight. A probability is undefined exactly when the total weight is zero. A code
with more encodings than another is never intrinsically worse on plaintexts
it covers. Mathlib-free. -/

public section

namespace Silmaril.Formats.Compression.Lossless.Analysis

universe u

variable {α : Type u}

/-- Swapping the two sides swaps the verdict. -/
theorem compareLengths_swap (policy : MissingPolicy) (a b : Option Nat) :
    compareLengths policy b a = (compareLengths policy a b).swap := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Compare.compareLengths_swap

/-- The realized comparison law keeps total weight. -/
theorem total_realized (policy : MissingPolicy) (joint : JointLaw α) :
    (realized policy joint).total = joint.total := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Compare.total_realized

/-- The intrinsic comparison law keeps total weight. -/
theorem total_intrinsic (policy : MissingPolicy) (R S : Rel α) (law : Law α) :
    (intrinsic policy R S law).total = law.total := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Compare.total_intrinsic

/-- A probability is undefined exactly when the total weight is zero. -/
theorem probability_eq_none_iff {β : Type u} (law : Law β) (P : β → Prop) [DecidablePred P] :
    law.probability P = none ↔ law.total = 0 := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Compare.probability_eq_none_iff

/-- A code with more encodings is never intrinsically worse where it has an encoding. -/
theorem not_firstBetter_of_le {R S : Rel α} (le : ∀ stored x, R stored x → S stored x) (policy : MissingPolicy)
    (x : α) (hs : ∃ stored, S stored x) : compareLengths policy (minLength S x) (minLength R x) ≠ .secondBetter := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Compare.not_firstBetter_of_le <;> assumption

/-- Hence the smaller code is never intrinsically better, on any law covered by the larger one. -/
theorem mass_intrinsic_secondBetter_of_le {R S : Rel α} (le : ∀ stored x, R stored x → S stored x)
    (policy : MissingPolicy) (law : Law α) (covers : ∀ p ∈ law, ∃ stored, S stored p.1) :
    (intrinsic policy S R law).mass (· = .secondBetter) = 0 := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Compare.mass_intrinsic_secondBetter_of_le <;> assumption

end Silmaril.Formats.Compression.Lossless.Analysis
