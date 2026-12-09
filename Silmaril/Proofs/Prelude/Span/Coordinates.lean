module

public import Silmaril.Prelude.Span.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Prelude.Span

open Silmaril.Span

theorem ofBounds_eq_some_iff {start stop : Nat} {span : Span} :
    Span.ofBounds start stop = some span ↔ span.start = start ∧ span.stop = stop := by
  unfold Span.ofBounds
  rcases span with ⟨offset, length⟩
  simp only [Span.stop]
  split
  · rw [Option.some.injEq, Span.mk.injEq]
    omega
  · simp
    omega

theorem relative_reconstruct_eq_some_iff {relative parent child : Span} :
    relative.reconstruct parent = some child ↔
      relative.Fits parent.length ∧ child.start = parent.start + relative.start ∧
        child.length = relative.length := by
  rcases child with ⟨start, length⟩
  unfold Span.reconstruct
  split <;> simp_all [eq_comm]

theorem relative_erase_eq_some_iff {relative parent child : Span} :
    Span.erase parent child = some relative ↔
      child.Within parent ∧ relative.start = child.start - parent.start ∧
        relative.length = child.length := by
  constructor
  · intro heq
    unfold Span.erase at heq
    split at heq
    · cases relative
      simp_all
    · simp_all
  · rintro ⟨h, hstart, hlength⟩
    unfold Span.erase
    split
    · cases relative
      simp_all
    · contradiction

theorem relative_within {relative parent child : Span}
    (h : relative.reconstruct parent = some child) : child.Within parent := by
  rcases relative with ⟨relativeStart, relativeLength⟩
  rcases parent with ⟨parentStart, parentLength⟩
  rcases child with ⟨childStart, childLength⟩
  rcases relative_reconstruct_eq_some_iff.mp h with ⟨fits, hstart, hlength⟩
  change childStart = parentStart + relativeStart at hstart
  change childLength = relativeLength at hlength
  change relativeStart + relativeLength ≤ parentLength at fits
  change parentStart ≤ childStart ∧ childStart + childLength ≤ parentStart + parentLength
  constructor
  · omega
  · omega

theorem relative_reconstruct_erase {parent child : Span} (h : child.Within parent) :
    (Span.erase parent child).bind (·.reconstruct parent) = some child := by
  rcases parent with ⟨parentStart, parentLength⟩
  rcases child with ⟨childStart, childLength⟩
  change parentStart ≤ childStart ∧ childStart + childLength ≤ parentStart + parentLength at h
  let relative : Span := ⟨childStart - parentStart, childLength⟩
  have erased : Span.erase ⟨parentStart, parentLength⟩ ⟨childStart, childLength⟩ = some relative := by
    apply relative_erase_eq_some_iff.mpr
    constructor
    · exact h
    · constructor
      · rfl
      · rfl
  have placed : relative.reconstruct ⟨parentStart, parentLength⟩ = some ⟨childStart, childLength⟩ := by
    apply relative_reconstruct_eq_some_iff.mpr
    constructor
    · change (childStart - parentStart) + childLength ≤ parentLength
      omega
    · constructor
      · dsimp [relative]
        change childStart = parentStart + (childStart - parentStart)
        omega
      · rfl
  simp [erased, placed]

theorem relative_erase_reconstruct {parent : Span} {relative : Span} (h : relative.Fits parent.length) :
    (relative.reconstruct parent).bind (Span.erase parent) = some relative := by
  rcases parent with ⟨parentStart, parentLength⟩
  rcases relative with ⟨relativeStart, relativeLength⟩
  change relativeStart + relativeLength ≤ parentLength at h
  let child : Span := ⟨parentStart + relativeStart, relativeLength⟩
  have rebuilt : (⟨relativeStart, relativeLength⟩ : Span).reconstruct
      ⟨parentStart, parentLength⟩ = some child := by
    apply relative_reconstruct_eq_some_iff.mpr
    constructor
    · exact h
    · constructor <;> simp [child]
  have erased : Span.erase ⟨parentStart, parentLength⟩ child = some ⟨relativeStart, relativeLength⟩ := by
    apply relative_erase_eq_some_iff.mpr
    constructor
    · change parentStart ≤ parentStart + relativeStart ∧
        parentStart + relativeStart + relativeLength ≤ parentStart + parentLength
      constructor <;> omega
    · constructor
      · dsimp [child]
        omega
      · rfl
  simp [rebuilt, erased]

theorem signed_reconstruct_eq_some_iff {span : SignedRelative} {parentStart : Nat} {child : Span} :
    span.reconstruct parentStart = some child ↔
      (child.start : Int) = (parentStart : Int) + span.offset ∧ child.length = span.length := by
  rcases child with ⟨start, length⟩
  dsimp only [SignedRelative.reconstruct]
  split
  · rw [Option.some.injEq, Span.mk.injEq]
    omega
  · simp
    omega

theorem signed_reconstruct_eq_none_iff {span : SignedRelative} {parentStart : Nat} :
    span.reconstruct parentStart = none ↔ (parentStart : Int) + span.offset < 0 := by
  dsimp only [SignedRelative.reconstruct]
  split <;> simp_all <;> omega

theorem signed_fits_iff {span : SignedRelative} {parentStart limit : Nat} :
    span.Fits parentStart limit ↔
      ∃ child, span.reconstruct parentStart = some child ∧ child.Fits limit := by
  constructor
  · rintro ⟨start, stop⟩
    refine ⟨⟨((parentStart : Int) + span.offset).toNat, span.length⟩, ?_, ?_⟩
    · simp [SignedRelative.reconstruct, start]
    · simp only [Span.Fits, Span.stop]
      omega
  · rintro ⟨child, rebuilt, fits⟩
    rcases signed_reconstruct_eq_some_iff.mp rebuilt with ⟨start, length⟩
    simp only [SignedRelative.Fits, ← start, ← length]
    simp only [Span.Fits, Span.stop] at fits
    omega

theorem signed_reconstruct_erase (parentStart : Nat) (child : Span) :
    (SignedRelative.erase parentStart child).reconstruct parentStart = some child := by
  rw [signed_reconstruct_eq_some_iff]
  simp only [SignedRelative.erase, and_true]
  omega

theorem signed_erase_reconstruct {span : SignedRelative} {parentStart : Nat} {child : Span}
    (h : span.reconstruct parentStart = some child) : SignedRelative.erase parentStart child = span := by
  rcases signed_reconstruct_eq_some_iff.mp h with ⟨start, length⟩
  cases span
  simp only [SignedRelative.erase, SignedRelative.mk.injEq] at *
  omega

theorem end_erase_reconstruct {span : EndRelative} {parent child : Span}
    (h : span.reconstruct parent = some child) : EndRelative.erase parent child = span := by
  rcases span with ⟨offset, length⟩
  have signed := signed_erase_reconstruct (span := ⟨offset, length⟩) (parentStart := parent.stop) h
  simpa [EndRelative.erase, SignedRelative.erase] using signed

end Silmaril.Proofs.Prelude.Span
