module
public import Silmaril.Formats.Sqlite.Wal.Wire.Blob.Defs

import Silmaril.Formats.Sqlite.File.Image.Blob.Thms

public section
namespace Silmaril.Proofs.SqliteWal
open Formats.Sqlite.Wal Wire

theorem admitted (budget : Nat) (b : ByteArray) (c : Checked) :
    Checked.read? budget b = some c ↔ b = c.source ∧ b.size ≤ budget := by
  rw [Checked.read?, Option.pbind_eq_some_iff]
  constructor
  · rintro ⟨l, h, e⟩
    exact ⟨congrArg Checked.encode (Option.some.inj e), ((recognize?_iff _ _ _).mp h).1⟩
  · rintro ⟨rfl, h⟩
    exact ⟨c.log, (recognize?_iff _ _ _).mpr ⟨h, c.valid⟩, rfl⟩

theorem visible (v : Snapshot.Visible) :
    Blob.CanonImage v.snapshot (Blob.toBlob v) := by
  constructor
  · change v.snapshot.Coherent ∧ v.snapshot.image? = some (Blob.ofBytes v.contents).out
    rw [Blob.out_ofBytes]; exact ⟨v.coherent, v.image?_eq⟩
  · intro b hb
    apply Blob.out_inj
    exact (Option.some.inj (hb.2.symm.trans v.image?_eq)).trans (Blob.out_ofBytes _).symm

theorem visible_iff (c : Checked) (base : ByteArray) (budget : Nat) :
    (c.visible? base budget).isSome ↔ (c.snapshot base).Coherent ∧
      (c.snapshot base).size * c.log.header.pageSize ≤ budget := by
  let s := c.snapshot base
  change _ ↔ s.Coherent ∧ s.size * s.header.pageSize ≤ budget
  unfold Checked.visible?
  dsimp only
  split
  · rename_i tooBig
    change s.size * s.header.pageSize > budget at tooBig
    simp [Nat.not_le_of_gt tooBig]
  · rename_i fits
    change ¬ s.size * s.header.pageSize > budget at fits
    split
    · rename_i covered
      exact ⟨fun _ => ⟨c.coherent base (s.baseCovers covered), Nat.le_of_not_gt fits⟩,
        fun _ => rfl⟩
    · rename_i missing
      refine ⟨by simp, fun ⟨hc, _⟩ => False.elim (missing ?_)⟩
      intro j hj
      by_cases h : InLog s.wal s.header s.mark (j+1)
      · obtain ⟨k, hk⟩ := h.exists_last
        exact .inr (Option.isSome_iff_exists.mpr ⟨k, (latest_some_iff _ _ _ _ _).mpr hk⟩)
      · exact .inl (hc.base (j+1) (by omega) hj h)

theorem frameHeaderRead {r : Raw} {k : Nat} (f : FrameAt r k) :
    Blob.ReadBoth (Blob.segment ⟨0, frameHeaderSize⟩) f f.headerBytes := by
  have bound : frameHeaderSize ≤ f.span.length := Nat.le_add_left _ _
  have fits : (Span.mk 0 frameHeaderSize).Fits (Blob.bytes f).size := by
    rw [Blob.bytes_size]
    exact bound
  rw [Blob.readBoth_segment_iff, Blob.segment?, ite_eq_left fits]
  change some ((r.source.extract (0 + f.span.start) (0 + f.span.start + f.span.length)).extract
    0 frameHeaderSize) = some (r.source.extract (0 + f.span.start) (0 + f.span.start + frameHeaderSize))
  simp only [ByteArray.extract_extract, Nat.zero_add, Nat.add_zero, min_eq_left (Nat.add_le_add_left bound f.span.start)]

theorem framePageRead {r : Raw} {k : Nat} (f : FrameAt r k) :
    Blob.ReadBoth (Blob.segment ⟨frameHeaderSize, (Header.read r.source).pageSize⟩)
      f f.frame.page := by
  obtain ⟨_, _, _, _, _, src, start, len⟩ := Raw.frame?_fields f.read
  have fits : (Span.mk frameHeaderSize (Header.read r.source).pageSize).Fits (Blob.bytes f).size := by
    rw [Blob.bytes_size]
    change frameHeaderSize + (Header.read r.source).pageSize ≤ (Header.read r.source).pageSize + frameHeaderSize
    omega
  rw [Blob.readBoth_segment_iff, Blob.segment?, ite_eq_left fits]
  change some ((r.source.extract (0 + f.span.start) (0 + f.span.start + f.span.length)).extract
    frameHeaderSize (frameHeaderSize + (Header.read r.source).pageSize)) =
    some (f.frame.page.source.data.extract f.frame.page.start (f.frame.page.start + f.frame.page.length))
  simp only [src, start, len, ByteArray.extract_extract, FrameAt.span, frameSize, Nat.zero_add,
    Nat.add_comm (Header.read r.source).pageSize, Nat.add_assoc, min_self]

private theorem readPrefix (b : ByteArray) (len : 32 ≤ b.size) :
    Header.read (b.extract 0 32) = Header.read b := by
  have same (j : Nat) (hj : j < 32) : byte (b.extract 0 32) j = byte b j := by
    have h₁ : j < (b.extract 0 32).size := by rw [ByteArray.size_extract]; omega
    have h₂ : j < b.size := by omega
    simp only [byte, getElem?_pos (b.extract 0 32) j h₁, getElem?_pos b j h₂, ByteArray.getElem_extract, Nat.zero_add]
  have word (j : Nat) (hj : j ≤ 28) : be32 (b.extract 0 32) j = be32 b j := by
    simp (disch := omega) only [be32, same]
  simp (disch := omega) only [Header.read, word]

theorem headerValue {r : Raw} {x : HeaderBytes} (h : r.headerBytes? = some x) :
    r.header? = some x.value := by
  obtain ⟨b, seg, dec⟩ := Option.bind_eq_some_iff.mp h
  have len : 32 ≤ r.source.size := by
    by_contra short
    have bad : ¬ (Span.mk 0 headerSize).Fits (Blob.bytes r).size := short
    rw [(Blob.segment?_eq_none _ _).mpr bad] at seg
    contradiction
  have bytesEq : r.source.extract 0 32 = x.data := by
    rw [Blob.segment?, ite_eq_left (show (Span.mk 0 headerSize).Fits (Blob.bytes r).size from len)] at seg
    exact (Option.some.inj seg).trans (Formats.Sqlite.WireBytes.decode?_eq_some.mp dec)
  rw [Raw.header?, ite_eq_left (show headerSize ≤ r.source.size from len), ← readPrefix _ len, bytesEq]
  exact x.decoded

end Silmaril.Proofs.SqliteWal
