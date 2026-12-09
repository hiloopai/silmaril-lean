module

public import Silmaril.Formats.Sqlite.File.PagePatch.Defs
import Silmaril.Formats.Sqlite.File.Thms
import Init.Data.ByteArray.Lemmas

public section
namespace Silmaril.Proofs.Formats.Sqlite.File.PagePatch

open Silmaril.Formats Silmaril.Formats.Sqlite.File

private theorem copy_effect (old new : ByteArray) (pos : Nat) (fits : pos + new.size ≤ old.size) :
    let out := new.copySlice 0 old pos new.size
    out.size = old.size ∧ ∀ i : Nat, out[i]? =
      if pos ≤ i ∧ i < pos + new.size then new[i - pos]? else old[i]? := by
  simp only [ByteArray.copySlice_eq_append, ByteArray.size_data, Nat.sub_zero, Nat.zero_add,
    min_self, ByteArray.extract_zero_size]
  constructor
  · simp only [ByteArray.size_append, ByteArray.size_extract]
    omega
  intro i
  change ((_ ++ _ ++ _ : ByteArray).data)[i]? =
    if pos ≤ i ∧ i < pos + new.size then new.data[i - pos]? else old.data[i]?
  simp only [ByteArray.data_append, ByteArray.data_extract, Array.getElem?_append,
    Array.getElem?_extract, Array.size_append, Array.size_extract, ByteArray.size_data,
    Nat.min_eq_left (by omega : pos ≤ old.size), min_self, Nat.sub_zero, Nat.zero_add]
  grind [ByteArray.size_data]

theorem apply?_effect {patch : PagePatch} {image : Image} {out : Bytes}
    (h : patch.apply? image = some out) : patch.Effect image out := by
  simp only [PagePatch.apply?, PagePatch.span?, Image.usablePage?,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨span, ⟨usable, ⟨page, hp, hu⟩, hs⟩, h⟩ := h
  obtain ⟨lo, hi, src, start, _⟩ := Image.page?_spec _ _ _ hp
  obtain ⟨usrc, ustart, ulen, _⟩ := View.sub?_spec _ _ _ _ hu
  obtain ⟨ssrc, sstart, slen, bound⟩ := View.sub?_spec _ _ _ _ hs
  have pos : span.start = patch.start image.header.pageSize := by
    simp [PagePatch.start, sstart, ustart, start]
  have source : span.source = image.source := ssrc.trans (usrc.trans src)
  have bounded := span.bounded
  rw [source, pos, slen] at bounded
  split at h
  next checks =>
    obtain ⟨positive, width, pre⟩ := checks
    have bytes := congrArg Bytes.data pre
    simp only [View.materialize, source, pos, slen] at bytes
    cases h
    refine ⟨⟨lo, hi⟩, ulen ▸ bound, bounded, ⟨positive, width⟩, bytes, ?_, ?_⟩ <;>
      rw [pos, width] <;> rw [width] at bounded
    · exact (copy_effect _ _ _ bounded).1
    · exact (copy_effect _ _ _ bounded).2
  next => cases h

end Silmaril.Proofs.Formats.Sqlite.File.PagePatch
