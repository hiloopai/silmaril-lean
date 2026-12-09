module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Collection.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Thms
public import Silmaril.Formats.Parquet.PageBody.Collection.Body.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Collection

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody
open Silmaril.Formats.Parquet.FlatColumn.Expanded

theorem readOptionalV2_sound {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (codecId : Int) (sizes : ScalarPage.Sizes) (counts : V2Counts)
    (isCompressed : Option Bool) (stored : List UInt8) {slots : List (Option Int32)}
    (h : readOptionalV2 C limits codecId sizes counts isCompressed stored = .ok slots) :
    OptionalV2PageWith t codecId sizes counts isCompressed stored slots := by
  unfold readOptionalV2 at h
  split at h
  · cases h
  · cases h
  · rename_i levels values hbody
    cases hcheck : checkOptionalV2Int32 counts levels values with
    | none => simp [hcheck] at h
    | some out =>
      simp only [hcheck, Except.ok.injEq] at h
      subst h
      exact ⟨levels, values, bodyWith_sound C limits codecId sizes _ stored hbody,
        (checkOptional_iff counts levels values out).mp hcheck⟩

theorem optional_extents {t : Lossless.Table Lossless.Bytes Int} {codecId : Int} {sizes : ScalarPage.Sizes}
    {counts : V2Counts} {isCompressed : Option Bool} {stored : List UInt8} {slots : List (Option Int32)}
    (h : OptionalV2PageWith t codecId sizes counts isCompressed stored slots) :
    ∃ levels encoded,
      stored = levels ++ encoded ∧ levels.length = counts.definitionBytes ∧
      encoded.length = sizes.compressed - counts.definitionBytes ∧
      stored.length = sizes.compressed ∧
      sizes.uncompressed = counts.definitionBytes + 4 * (counts.numValues - counts.nulls) ∧
      slots.length = counts.numValues ∧ slots.count none = counts.nulls := by
  obtain ⟨levels, values, ⟨n, r, rb, db, ic, hv, h1, h2, hlev, enc, hst, slice⟩, opt⟩ := h
  obtain ⟨hsl, hnull, hvl⟩ := optional_counts opt
  obtain ⟨⟨hrb, _, _⟩, hdl, _⟩ := opt
  simp only [V2Counts.version, ScalarPage.Version.v2.injEq] at hv
  obtain ⟨_, _, rfl, rfl, _⟩ := hv
  obtain ⟨hs, hu, _⟩ := slice
  rw [hrb] at hs hu h1 h2 hlev
  refine ⟨levels, enc, hst, hdl, by simpa using hs, ?_, ?_, hsl, hnull⟩
  · rw [hst, List.length_append, hdl, hs]; omega
  · rw [hvl] at hu; omega

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Collection
