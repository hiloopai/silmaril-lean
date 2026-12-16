module

public import Silmaril.Formats.Sqlite.PageTree.Blob.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.PageTree

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.PageTree

theorem contents_eq (v : StoreView) :
    v.contents = v.store.contents.extract v.start (v.start + v.length) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  exact KBytes.toList_slice _ _ _ v.store.wf (v.store.len_eq.symm ▸ v.bounded)

theorem sub_read {v w : StoreView} {off len : Nat} (h : v.sub? off len = some w) :
    Blob.ReadBoth (Blob.segment ⟨off, len⟩) v w := by
  unfold StoreView.sub? at h
  split at h
  · rename_i bound
    rw [Blob.readBoth_segment_iff]
    change Blob.segment? _ v.contents = some w.contents
    have hit : (Span.mk off len).Fits v.contents.size := by
      change off + len ≤ v.contents.size
      rwa [StoreView.contents_size]
    rw [Blob.segment?, ite_eq_left hit, contents_eq, contents_eq, ByteArray.extract_extract]
    cases h
    simp only [Span.stop, Nat.min_eq_left (Nat.add_le_add_left bound v.start), Nat.add_assoc]
  · cases h

theorem full_isSome (i : PageTree.Image) (n : Nat) :
    (File.Image.fullView? i n).isSome ↔ 0 < n ∧ n ≤ i.logicalPageCount ∧
      i.cfg.physicalOffset n 0 + i.cfg.pageSize ≤ i.store.logicalLen := by
  change ((if n = 0 ∨ i.logicalPageCount < n then none else
    (StoreView.ofStore i.store).sub? (i.cfg.physicalOffset n 0) i.cfg.pageSize).bind some).isSome ↔ _
  simp [StoreView.sub?, StoreView.ofStore]; split <;> simp_all <;> omega

theorem full_spec {i : PageTree.Image} {n : Nat} {v : StoreView}
    (h : File.Image.fullView? i n = some v) :
    v.store = i.store ∧ v.start = i.cfg.physicalOffset n 0 ∧ v.length = i.cfg.pageSize := by
  obtain ⟨p, hp, e⟩ := Option.bind_eq_some_iff.mp h
  change some p = some v at e
  cases e
  change (if n = 0 ∨ i.logicalPageCount < n then none else
    (StoreView.ofStore i.store).sub? (i.cfg.physicalOffset n 0) i.cfg.pageSize) = some _ at hp
  unfold StoreView.sub? at hp
  split at hp
  · cases hp
  · split at hp <;> cases hp
    simp [StoreView.ofStore]

theorem usable_spec {i : PageTree.Image} {n : Nat} {v : StoreView}
    (h : File.Image.usableView? i n = some v) :
    v.store = i.store ∧ v.start = i.cfg.physicalOffset n 0 ∧ v.length = i.cfg.usableSize := by
  unfold File.Image.usableView? at h
  split at h
  · cases h
  · obtain ⟨p, hp, hv⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, off, _⟩ := full_spec hp
    change p.sub? 0 i.cfg.usableSize = some v at hv
    unfold StoreView.sub? at hv
    split at hv <;> cases hv
    exact ⟨e, off, rfl⟩

theorem usable_isSome (i : PageTree.Image) (n : Nat) :
    (File.Image.usableView? i n).isSome = (File.Image.fullView? i n).isSome := by
  change (if i.cfg.reserved > i.cfg.pageSize then none else
    (File.Image.fullView? i n).bind (fun (v : StoreView) => v.sub? 0 i.cfg.usableSize)).isSome = _
  rw [ite_eq_right (Nat.not_lt_of_ge i.cfg.reserved_le_pageSize)]
  cases h : File.Image.fullView? i n with
  | none => rfl
  | some v =>
    have inside : 0 + i.cfg.usableSize ≤ v.length := by
      rw [(full_spec h).2.2, Nat.zero_add]
      exact Nat.sub_le _ _
    simp only [Option.bind_some, StoreView.sub?, dite_eq_left inside, Option.isSome_some]

theorem full_byte {i : PageTree.Image} {n : Nat} {v : StoreView}
    (h : File.Image.fullView? i n = some v) (j : Nat) :
    i.pageByte? n j = v.byte? j := by
  obtain ⟨page, count, _⟩ := (full_isSome i n).1 (by simp [h])
  obtain ⟨store, start, len⟩ := full_spec h
  simp only [PageTree.Image.pageByte?, StoreView.byte?, store, start, len, Config.physicalOffset,
    Nat.add_zero, Nat.ne_of_gt page, Nat.not_lt_of_ge count, false_or, ← Nat.not_lt, ite_not]

theorem usable_byte {i : PageTree.Image} {n : Nat} {v : StoreView}
    (h : File.Image.usableView? i n = some v) (j : Nat) :
    i.usableByte? n j = v.byte? j := by
  obtain ⟨page, count, _⟩ := (full_isSome i n).1 (by rw [← usable_isSome, h]; rfl)
  obtain ⟨store, start, len⟩ := usable_spec h
  by_cases hit : j < i.cfg.usableSize
  · rw [PageTree.Image.usableByte?_eq_pageByte? hit, PageTree.Image.pageByte?_eq_store
      (Nat.ne_of_gt page) count (Nat.lt_of_lt_of_le hit (Nat.sub_le _ _))]
    simp only [StoreView.byte?, store, start, len, hit, ↓reduceIte, Config.physicalOffset, Nat.add_zero]
  · rw [PageTree.Image.usableByte?_reserved_tail (Nat.le_of_not_gt hit)]
    simp only [StoreView.byte?, len, hit, ↓reduceIte]

variable {P : Type} [StoragePage P]

theorem storage_read {v w : StoragePageView P} {off len : Nat} (h : v.sub? off len = some w) :
    Blob.ReadBoth (Blob.segment ⟨off, len⟩) v w := by
  unfold StoragePageView.sub? at h
  split at h
  · rename_i bound
    rw [Blob.readBoth_segment_iff]
    change Blob.segment? _ v.contents = some w.contents
    have hit : (Span.mk off len).Fits v.contents.size := by
      change off + len ≤ v.contents.size
      rwa [StoragePageView.contents_size]
    rw [Blob.segment?, ite_eq_left hit]
    cases h
    apply congrArg some
    apply ByteArray.ext_getElem
    · simp [Span.stop, Nat.min_eq_left bound]
    · intro j _ _
      rw [ByteArray.getElem_extract]
      simp [StoragePageView.contents, ByteArray.getElem_eq_getElem_data, Nat.add_assoc]
  · cases h

end Silmaril.Proofs.Formats.Sqlite.PageTree
