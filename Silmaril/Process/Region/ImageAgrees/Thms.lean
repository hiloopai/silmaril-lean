module

public import Silmaril.Machine.Memory.Agrees
public import Silmaril.Process.Region.Defs
public import Silmaril.Process.LPS.ELFImage
import Silmaril.Proofs.Process.Region.ImageAgrees

/-! # A loaded LPS segment window as a packed memory read

`Process.Region.imageByte image`, read as `Memory.ofReader`, agrees with the packed
little-endian value of a window of one loaded segment's stored bytes (`Memory.Agrees`,
`Memory.readPacked?`).

* The window is a `Span.Relative` (local offset and length) placed in the segment's span
  `⟨base, size⟩` by `Span.Relative.reconstruct`.
* The value is the checked `PackedNat.ofListLE?` of the stored window bytes, file slice and
  zero-filled BSS alike, with `imageByte`'s own byte conversion.
* The unique owner comes from membership and the loader's pairwise `ELFImage.Disjoint`
  (`owners_eq_singleton`), not from an `imageByte` equation.
* For an image accepted by `ELFImage.load`, the loader proves disjointness and
  `bytes.length = size` (`load_agrees_window`), and BSS lanes are a stored zero
  (`load_window_bss`).
* An address with no owner (gap) or several owners (overlap) reads `none`, so no value
  agrees there, not even `0` (`not_agrees_of_owners_ne_one`).

This is a statement about `imageByte` only. `LPS.memoryRead` (first segment containing the whole
span, with a read permission), `loadedMapping` and installed backing are different observers
and are unchanged. Proofs are in `Silmaril.Proofs.Process.Region.ImageAgrees`. -/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Process.Region

open Silmaril Silmaril.Machine

/-- In a pairwise-disjoint segment list, `imageByte`'s owner filter at an address inside `seg`
is exactly `[seg]`. -/
theorem owners_eq_singleton {segs : List LPS.Segment} {seg : LPS.Segment}
    (hmem : seg ∈ segs) (hdis : segs.Pairwise LPS.ELFImage.Disjoint) {a : Nat}
    (lo : seg.base ≤ a) (hi : a < seg.base + seg.size) :
    segs.filter (fun s => s.base ≤ a && a < s.base + s.size) = [seg] :=
  Proofs.Process.Region.ImageAgrees.owners_eq_singleton hmem hdis lo hi

/-- Lane `i` of the window reads byte `i` of the packed value. -/
theorem readByte?_window {image : LPS.Image} {seg : LPS.Segment}
    (hmem : seg ∈ image.segments) (hdis : image.segments.Pairwise LPS.ELFImage.Disjoint)
    (hbytes : seg.bytes.length = seg.size)
    {w : Span.Relative} {s : Span.Absolute} (hs : w.reconstruct ⟨seg.base, seg.size⟩ = some s)
    {v : PackedNat (8 * s.length)}
    (hv : PackedNat.ofListLE?
      (((seg.bytes.drop w.offset).take w.length).map fun b => UInt8.ofNat b.toNat) = some v)
    {i : Nat} (hi : i < s.length) :
    (Machine.Memory.ofReader (imageByte image)).readByte? (s.start + i) = some (v.getByte i) :=
  Proofs.Process.Region.ImageAgrees.readByte?_window hmem hdis hbytes hs hv hi

/-- The window agrees with the packed value, and the executable packed read returns it. -/
theorem agrees_window {image : LPS.Image} {seg : LPS.Segment}
    (hmem : seg ∈ image.segments) (hdis : image.segments.Pairwise LPS.ELFImage.Disjoint)
    (hbytes : seg.bytes.length = seg.size)
    {w : Span.Relative} {s : Span.Absolute} (hs : w.reconstruct ⟨seg.base, seg.size⟩ = some s)
    {v : PackedNat (8 * s.length)}
    (hv : PackedNat.ofListLE?
      (((seg.bytes.drop w.offset).take w.length).map fun b => UInt8.ofNat b.toNat) = some v) :
    (Machine.Memory.ofReader (imageByte image)).Agrees s v ∧
      (Machine.Memory.ofReader (imageByte image)).readPacked? s = some v :=
  Proofs.Process.Region.ImageAgrees.agrees_window hmem hdis hbytes hs hv

/-- For an image accepted by the checked ELF loader, only the window placement and the packing
of the stored bytes remain as premises. -/
theorem load_agrees_window {isa : LPS.UserIsa} {policy : LPS.ELFImage.Policy}
    {file : Formats.ELF.Bytes} {image : LPS.Image}
    (hload : LPS.ELFImage.load isa policy file = some image)
    {seg : LPS.Segment} (hmem : seg ∈ image.segments)
    {w : Span.Relative} {s : Span.Absolute} (hs : w.reconstruct ⟨seg.base, seg.size⟩ = some s)
    {v : PackedNat (8 * s.length)}
    (hv : PackedNat.ofListLE?
      (((seg.bytes.drop w.offset).take w.length).map fun b => UInt8.ofNat b.toNat) = some v) :
    (Machine.Memory.ofReader (imageByte image)).Agrees s v ∧
      (Machine.Memory.ofReader (imageByte image)).readPacked? s = some v :=
  Proofs.Process.Region.ImageAgrees.load_agrees_window hload hmem hs hv

/-- A window lane past the PT_LOAD file size is the loader-established zero, in the packed
value and as a stored `some 0` byte. -/
theorem load_window_bss {isa : LPS.UserIsa} {policy : LPS.ELFImage.Policy}
    {file : Formats.ELF.Bytes} {image : LPS.Image}
    (hload : LPS.ELFImage.load isa policy file = some image)
    {ph : Formats.ELF.ProgramHeader} (hmem : LPS.ELFImage.segment file ph ∈ image.segments)
    (inside : ph.offset + ph.fileSize ≤ file.size)
    {w : Span.Relative} {s : Span.Absolute}
    (hs : w.reconstruct ⟨ph.virtualAddress, ph.memorySize⟩ = some s)
    {v : PackedNat (8 * s.length)}
    (hv : PackedNat.ofListLE? ((((LPS.ELFImage.segment file ph).bytes.drop w.offset).take
      w.length).map fun b => UInt8.ofNat b.toNat) = some v)
    {i : Nat} (hi : i < s.length) (hbss : ph.fileSize ≤ w.offset + i) :
    v.getByte i = 0 ∧
      (Machine.Memory.ofReader (imageByte image)).readByte? (s.start + i) = some 0 :=
  Proofs.Process.Region.ImageAgrees.load_window_bss hload hmem inside hs hv hi hbss

/-- A requested address with no owner or several owners: no packed value agrees. -/
theorem not_agrees_of_owners_ne_one {image : LPS.Image} {s : Span.Absolute} {i : Nat}
    (hi : i < s.length)
    (hown : (image.segments.filter fun t =>
      t.base ≤ s.start + i && s.start + i < t.base + t.size).length ≠ 1)
    (v : PackedNat (8 * s.length)) : ¬ (Machine.Memory.ofReader (imageByte image)).Agrees s v :=
  Proofs.Process.Region.ImageAgrees.not_agrees_of_owners_ne_one hi hown v

end Silmaril.Process.Region
