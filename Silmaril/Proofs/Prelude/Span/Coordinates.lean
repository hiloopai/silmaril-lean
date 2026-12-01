module

public import Silmaril.Prelude.Span.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Prelude.Span

open Silmaril.Span

theorem ofBounds_eq_some_iff {start stop : Nat} {span : Absolute} :
    Absolute.ofBounds start stop = some span ↔ span.start = start ∧ span.stop = stop := by
  unfold Absolute.ofBounds
  rcases span with ⟨offset, length⟩
  simp only [Absolute.stop]
  split
  · rw [Option.some.injEq, Absolute.mk.injEq]
    omega
  · simp
    omega

theorem relative_reconstruct_eq_some_iff {span : Relative} {parent child : Absolute} :
    span.reconstruct parent = some child ↔
      span.Fits parent.length ∧ child.start = parent.start + span.offset ∧
        child.length = span.length := by
  rcases child with ⟨start, length⟩
  unfold Relative.reconstruct
  split <;> simp_all [eq_comm]

theorem relative_erase_eq_some_iff {span : Relative} {parent child : Absolute} :
    Relative.erase parent child = some span ↔ span.reconstruct parent = some child := by
  rw [relative_reconstruct_eq_some_iff]
  rcases span with ⟨offset, length⟩
  unfold Relative.erase
  simp only [Relative.Fits]
  split
  · rename_i within
    rcases within with ⟨start, stop⟩
    simp only [Absolute.stop] at stop
    rw [Option.some.injEq, Relative.mk.injEq]
    omega
  · rename_i outside
    simp only [Absolute.Within, Absolute.stop] at outside
    simp
    omega

theorem relative_within {span : Relative} {parent child : Absolute}
    (h : span.reconstruct parent = some child) : child.Within parent := by
  rcases relative_reconstruct_eq_some_iff.mp h with ⟨fits, start, length⟩
  simp only [Relative.Fits] at fits
  simp only [Absolute.Within, Absolute.stop, start, length]
  omega

theorem relative_reconstruct_erase {parent child : Absolute} (h : child.Within parent) :
    (Relative.erase parent child).bind (·.reconstruct parent) = some child := by
  let span : Relative := ⟨child.start - parent.start, child.length⟩
  have erased : Relative.erase parent child = some span := by simp [Relative.erase, h, span]
  simp [erased, relative_erase_eq_some_iff.mp erased]

theorem relative_erase_reconstruct {parent : Absolute} {span : Relative} (h : span.Fits parent.length) :
    (span.reconstruct parent).bind (Relative.erase parent) = some span := by
  let child : Absolute := ⟨parent.start + span.offset, span.length⟩
  have rebuilt : span.reconstruct parent = some child := by simp [Relative.reconstruct, h, child]
  simp [rebuilt, relative_erase_eq_some_iff.mpr rebuilt]

theorem signed_reconstruct_eq_some_iff {span : SignedRelative} {parentStart : Nat} {child : Absolute} :
    span.reconstruct parentStart = some child ↔
      (child.start : Int) = (parentStart : Int) + span.offset ∧ child.length = span.length := by
  rcases child with ⟨start, length⟩
  dsimp only [SignedRelative.reconstruct]
  split
  · rw [Option.some.injEq, Absolute.mk.injEq]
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
    · simp only [Absolute.Fits, Absolute.stop]
      omega
  · rintro ⟨child, rebuilt, fits⟩
    rcases signed_reconstruct_eq_some_iff.mp rebuilt with ⟨start, length⟩
    simp only [SignedRelative.Fits, ← start, ← length]
    simp only [Absolute.Fits, Absolute.stop] at fits
    omega

theorem signed_reconstruct_erase (parentStart : Nat) (child : Absolute) :
    (SignedRelative.erase parentStart child).reconstruct parentStart = some child := by
  rw [signed_reconstruct_eq_some_iff]
  simp only [SignedRelative.erase, and_true]
  omega

theorem signed_erase_reconstruct {span : SignedRelative} {parentStart : Nat} {child : Absolute}
    (h : span.reconstruct parentStart = some child) : SignedRelative.erase parentStart child = span := by
  rcases signed_reconstruct_eq_some_iff.mp h with ⟨start, length⟩
  cases span
  simp only [SignedRelative.erase, SignedRelative.mk.injEq] at *
  omega

theorem end_erase_reconstruct {span : EndRelative} {parent child : Absolute}
    (h : span.reconstruct parent = some child) : EndRelative.erase parent child = span := by
  rcases span with ⟨offset, length⟩
  have signed := signed_erase_reconstruct (span := ⟨offset, length⟩) (parentStart := parent.stop) h
  simpa [EndRelative.erase, SignedRelative.erase] using signed

end Silmaril.Proofs.Prelude.Span
