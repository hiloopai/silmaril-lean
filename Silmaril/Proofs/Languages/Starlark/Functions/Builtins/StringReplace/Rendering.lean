module

public import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringReplace.Sites

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins

theorem render_eq {source new : ByteArray} {width cursor : Nat} {sites : List Nat} {bytes : ByteArray}
    (ran : ReplacementBytes source new width cursor sites bytes) (built : ByteArray) :
    renderReplacement source new width cursor built sites = built ++ bytes := by
  induction ran generalizing built with
  | tail => rfl
  | splice _ ih =>
    rw [renderReplacement, ih]
    simp only [ByteArray.append_assoc]

theorem render_total (source new : ByteArray) (width cursor : Nat) (sites : List Nat) :
    ∃ bytes, ReplacementBytes source new width cursor sites bytes := by
  induction sites generalizing cursor with
  | nil => exact ⟨_, .tail⟩
  | cons offset rest ih =>
    obtain ⟨bytes, ran⟩ := ih (offset + width)
    exact ⟨_, .splice ran⟩

theorem rendering_valid_size {source new : String} {width cursor : Nat} {sites : List Nat} {bytes : ByteArray}
    (order : ValidReplacementSites source width cursor sites)
    (start : (String.Pos.Raw.mk cursor).IsValid source)
    (rendered : ReplacementBytes source.toUTF8 new.toUTF8 width cursor sites bytes)
    (total : Nat) : bytes.IsValidUTF8 ∧
      replacementByteSize source.toUTF8.size width new.toUTF8.size cursor total sites = total + bytes.size := by
  induction order generalizing bytes total with
  | done =>
    cases rendered
    exact ⟨start.isValidUTF8_extract_utf8ByteSize, by simp [replacementByteSize, ByteArray.size_extract]⟩
  | @next cursor offset sites prior first last following ih =>
    cases rendered with
    | splice residual =>
      have upper : offset ≤ source.toUTF8.size := by
        simpa [String.Pos.Raw.le_iff] using first.le_rawEndPos
      have validGap : (source.toUTF8.extract cursor offset).IsValidUTF8 :=
        (String.Pos.Raw.isValidUTF8_extract_iff ⟨cursor⟩ ⟨offset⟩ prior first.le_rawEndPos).mpr
          (.inr ⟨start, first⟩)
      obtain ⟨validTail, size⟩ := ih last residual (total + (offset - cursor) + new.toUTF8.size)
      refine ⟨(validGap.append new.isValidUTF8).append validTail, ?_⟩
      rw [replacementByteSize, size, ByteArray.size_append, ByteArray.size_append,
        ByteArray.size_extract, Nat.min_eq_left upper]
      omega

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
