module

public import Silmaril.Formats.Sqlite.File.PageRead.Defs
public import Silmaril.Formats.Sqlite.File.Thms
public import Silmaril.Formats.Sqlite.File.View.Materialize.Thms
public import Silmaril.Prelude.Pages.Read.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.File.PageRead

open Silmaril.Formats Silmaril.Formats.Sqlite.File
open Silmaril.PageRead

theorem dense_view (view : View) : Dense view := by
  intro i
  change (View.Ops.byte? view i).isSome ↔ i < View.Ops.extent view
  by_cases h : i < View.Ops.extent view
  · exact ⟨fun _ => h, fun _ => Option.isSome_iff_exists.mpr (View.LawfulOps.byte?_inBounds _ _ h)⟩
  · simp [h, View.LawfulOps.byte?_outOfBounds view i (Nat.le_of_not_gt h)]

theorem readExact?_of_sub? (view part : View) (off n : Nat)
    (h : view.sub? off n = some part) :
    readExact? view off n = some part.materialize.toList := by
  have hl := (View.sub?_spec _ _ _ _ h).2.2.1
  apply (readExact?_eq_some_iff ..).mpr
  refine ⟨by rw [Bytes.length_toList, View.materialize_length, hl], fun i hi => ?_⟩
  rw [View.materialize_get? part i (by omega), View.sub?_read _ _ _ _ _ h hi]
  rfl

theorem pageRead_eq (image : Image) (number : Nat) :
    image.pageRead number =
      if number ≤ image.pageCount then Source.pages image.header.pageSize image.source number
      else none := by
  change _ = if number ≤ image.pageCount then
    ofReader image.header.pageSize (ByteSource.byte? image.source) number else none
  unfold Image.pageRead Image.page? ofReader
  by_cases hc : number ≤ image.pageCount
  · by_cases hs : image.header.pageSize = 0
    · simp [hc, hs]
    by_cases hn : number = 0
    · simp [hn, hs]
    simp only [hc, hs, hn, ↓reduceIte, or_self, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq, Nat.not_lt.mpr hc]
    let v := View.ofBytes image.source
    let off := (number - 1) * image.header.pageSize
    let n := image.header.pageSize
    have he : ByteSource.byte? image.source = ByteSource.byte? v := by
      funext i
      change image.source.data[i]? = if i < image.source.data.size then
        image.source.data[0 + i]? else none
      by_cases hi : i < image.source.data.size <;> simp [hi]
    rw [he]
    change ((v.sub? off n).map _) = readExact? v off n
    cases h : v.sub? off n with
    | some part => exact (readExact?_of_sub? v part off n h).symm
    | none =>
      have hbound : ¬ off + n ≤ v.length := by
        intro hb
        simp [View.sub?, hb] at h
      cases hr : readExact? v off n with
      | none => rfl
      | some bs =>
        have hall := (readExact?_isSome_iff v off n).mp (by rw [hr]; rfl)
        have hlast := (dense_view v _).mp (hall (n - 1) (by omega))
        change off + (n - 1) < v.length at hlast
        omega
  · simp [hc, Nat.lt_of_not_ge hc]

theorem image_agrees (image : Image) (size : Nat) :
    Agrees size (Source.pages size image) (ByteSource.byte? image.source) := by
  intro number bs h
  change (if size = image.header.pageSize then image.pageRead else fun _ => none) number = some bs at h
  split at h
  · subst size
    rw [pageRead_eq] at h
    split at h
    · exact h
    · contradiction
  · contradiction

theorem pageRead_hasCount (image : Image) (hs : 0 < image.header.pageSize)
    (hc : image.pageCount ≤ image.source.length / image.header.pageSize) :
    HasCount image.pageRead image.pageCount := by
  intro number
  rw [pageRead_eq]
  have hd : Dense image.source := dense_byteArray image.source.data
  have hh := dense_hasCount hd hs number
  change _ ↔ 0 < number ∧ number ≤ image.source.length / image.header.pageSize at hh
  split
  · rw [hh]; omega
  · simp_all

theorem pageRead_hasCount_of_parse? {source : Bytes} {image : Image}
    (h : Silmaril.Formats.Sqlite.File.parse? source = some image) :
    HasCount image.pageRead image.pageCount := by
  simp [Silmaril.Formats.Sqlite.File.parse?, Option.bind_eq_some_iff] at h
  obtain ⟨hdr, _, _, guards, rfl⟩ := h
  apply pageRead_hasCount
  · by_contra hz
    have : hdr.pageSize = 0 := by simpa using hz
    simp [this] at guards
    grind
  · simp_all

end Silmaril.Proofs.Formats.Sqlite.File.PageRead
