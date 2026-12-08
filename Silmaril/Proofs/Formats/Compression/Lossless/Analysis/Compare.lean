module

public import Silmaril.Formats.Compression.Lossless.Analysis.Compare.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Law
import Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Length

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Compare

open Silmaril.Formats.Compression.Lossless
open Silmaril.Formats.Compression.Lossless.Analysis

universe u

variable {α : Type u}

theorem compareLengths_swap (policy : MissingPolicy) (a b : Option Nat) :
    compareLengths policy b a = (compareLengths policy a b).swap := by
  cases a with
  | none => cases b with
    | none => rfl
    | some b => cases policy <;> simp [compareLengths, Comparison.swap]
  | some a => cases b with
    | none => cases policy <;> simp [compareLengths, Comparison.swap]
    | some b =>
      simp only [compareLengths]
      by_cases h1 : a < b
      · have : ¬ b < a := by omega
        simp [h1, this, Comparison.swap]
      · by_cases h2 : b < a <;> simp [h1, h2, Comparison.swap]

theorem total_realized (policy : MissingPolicy) (joint : JointLaw α) :
    (realized policy joint).total = joint.total :=
  Law.total_map _ joint

theorem total_intrinsic (policy : MissingPolicy) (R S : Rel α) (law : Law α) :
    (intrinsic policy R S law).total = law.total :=
  Law.total_map _ law

theorem probability_eq_none_iff {β : Type u} (law : Law β) (P : β → Prop) [DecidablePred P] :
    law.probability P = none ↔ law.total = 0 := by
  unfold Law.probability; split <;> simp_all

/-- A code with more encodings is never intrinsically worse when both have encodings. -/
theorem not_firstBetter_of_le {R S : Rel α} (le : ∀ stored x, R stored x → S stored x) (policy : MissingPolicy)
    (x : α) (hs : ∃ stored, S stored x) : compareLengths policy (minLength S x) (minLength R x) ≠ .secondBetter := by
  obtain ⟨m, hm⟩ : ∃ m, minLength S x = some m := by
    cases h : minLength S x with
    | some m => exact ⟨m, rfl⟩
    | none => exact absurd hs ((Length.minLength_eq_none_iff S x).mp h)
  rw [hm]
  cases h : minLength R x with
  | none =>
    simp only [compareLengths]
    split <;> simp
  | some n =>
    have hmin := (Length.minLength_eq_some_iff S x m).mp hm
    have hnin := (Length.minLength_eq_some_iff R x n).mp h
    have := Length.isMinLength_mono le hnin hmin
    simp only [compareLengths]
    split
    · simp
    · split
      · omega
      · simp

theorem mass_intrinsic_secondBetter_of_le {R S : Rel α} (le : ∀ stored x, R stored x → S stored x)
    (policy : MissingPolicy) (law : Law α) (covers : ∀ p ∈ law, ∃ stored, S stored p.1) :
    (intrinsic policy S R law).mass (· = .secondBetter) = 0 := by
  unfold intrinsic
  rw [Law.mass_map]
  unfold Law.mass
  induction law with
  | nil => rfl
  | cons p law ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun q hq => covers q (List.mem_cons_of_mem _ hq))]
    have := not_firstBetter_of_le le policy p.1 (covers p (List.mem_cons_self ..))
    simp [this]

end Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Compare
