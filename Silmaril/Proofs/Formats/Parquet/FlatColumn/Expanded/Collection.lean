module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Collection.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Thms
public import Silmaril.Formats.Parquet.PageBody.Collection.Body.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Collection

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody
open Silmaril.Formats.Parquet.FlatColumn.Expanded

theorem readRequiredV2_sound {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (codecId : Int) (sizes : ScalarPage.Sizes) (counts : V2Counts)
    (isCompressed : Option Bool) (stored : List UInt8) {slots : List (Option Int32)}
    (h : readRequiredV2 C limits codecId sizes counts isCompressed stored = .ok slots) :
    RequiredV2PageWith t codecId sizes counts isCompressed stored slots := by
  unfold readRequiredV2 at h
  split at h
  · cases h
  · cases h
  · rename_i levels values hbody
    cases hcheck : checkRequiredV2Int32 counts levels values with
    | none => simp [hcheck] at h
    | some out =>
      simp only [hcheck, Except.ok.injEq] at h
      subst h
      exact ⟨levels, values, bodyWith_sound C limits codecId sizes _ stored hbody,
        (check_iff counts levels values out).mp hcheck⟩

theorem extents {t : Lossless.Table Lossless.Bytes Int} {codecId : Int} {sizes : ScalarPage.Sizes}
    {counts : V2Counts} {isCompressed : Option Bool} {stored : List UInt8} {slots : List (Option Int32)}
    (h : RequiredV2PageWith t codecId sizes counts isCompressed stored slots) :
    stored.length = sizes.compressed ∧ sizes.uncompressed = 4 * counts.numValues ∧ slots.length = counts.numValues := by
  obtain ⟨levels, values, ⟨n, r, rb, db, ic, hv, _, _, hlev, enc, hst, slice⟩, req⟩ := h
  obtain ⟨⟨hrb, hdb, _, _⟩, hl, ints, hlen, _, hslots⟩ := req
  simp only [V2Counts.version, ScalarPage.Version.v2.injEq] at hv
  obtain ⟨_, _, rfl, rfl, _⟩ := hv
  rw [hrb, hdb] at slice
  subst hl
  simp only [List.nil_append] at hst
  subst hst
  obtain ⟨hs, hu, _⟩ := slice
  have hv4 := values_length (counts := counts) (levels := []) (values := values) (slots := slots)
    ⟨⟨hrb, hdb, by assumption, by assumption⟩, rfl, ints, hlen, by assumption, hslots⟩
  refine ⟨by simpa using hs, by simpa [hv4] using hu.symm, by rw [hslots, List.length_map, hlen]⟩

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Collection
