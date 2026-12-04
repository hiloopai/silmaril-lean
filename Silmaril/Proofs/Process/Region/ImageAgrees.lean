module

public import Silmaril.Machine.Memory.Agrees
public import Silmaril.Process.Region.Defs
public import Silmaril.Process.LPS.ELFImage

/-! Proofs for `Silmaril.Process.Region.ImageAgrees.Thms`. -/

public section
set_option autoImplicit false

namespace Silmaril.Proofs.Process.Region.ImageAgrees

open Silmaril Silmaril.Machine

/-- Unpack `Span.Relative.reconstruct`: the window fits and its absolute span. -/
private theorem reconstruct_eq_some {w : Span.Relative} {parent s : Span.Absolute}
    (hs : w.reconstruct parent = some s) :
    w.offset + w.length ≤ parent.length ∧ s = ⟨parent.start + w.offset, w.length⟩ := by
  unfold Span.Relative.reconstruct at hs
  by_cases h : w.Fits parent.length
  · rw [ite_eq_left h] at hs
    exact ⟨h, (Option.some.inj hs).symm⟩
  · rw [ite_eq_right h] at hs
    cases hs

theorem owners_eq_singleton {segs : List Process.LPS.Segment} {seg : Process.LPS.Segment}
    (hmem : seg ∈ segs) (hdis : segs.Pairwise Process.LPS.ELFImage.Disjoint) {a : Nat}
    (lo : seg.base ≤ a) (hi : a < seg.base + seg.size) :
    segs.filter (fun s => s.base ≤ a && a < s.base + s.size) = [seg] := by
  induction segs with
  | nil => cases hmem
  | cons t rest ih =>
    rw [List.pairwise_cons] at hdis
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hnil : rest.filter (fun s => s.base ≤ a && a < s.base + s.size) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        have hd := hdis.1 u hu
        simp only [Process.LPS.ELFImage.Disjoint] at hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt]
        omega
      rw [List.filter_cons_of_pos (by simp [lo, hi]), hnil]
    · have hd := hdis.1 seg hrest
      simp only [Process.LPS.ELFImage.Disjoint] at hd
      rw [List.filter_cons_of_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
        ih hrest hdis.2]

theorem readByte?_window {image : Process.LPS.Image} {seg : Process.LPS.Segment}
    (hmem : seg ∈ image.segments) (hdis : image.segments.Pairwise Process.LPS.ELFImage.Disjoint)
    (hbytes : seg.bytes.length = seg.size)
    {w : Span.Relative} {s : Span.Absolute} (hs : w.reconstruct ⟨seg.base, seg.size⟩ = some s)
    {v : PackedNat (8 * s.length)}
    (hv : PackedNat.ofListLE?
      (((seg.bytes.drop w.offset).take w.length).map fun b => UInt8.ofNat b.toNat) = some v)
    {i : Nat} (hi : i < s.length) :
    (Memory.ofReader (Process.Region.imageByte image)).readByte? (s.start + i) =
      some (v.getByte i) := by
  obtain ⟨hfit, rfl⟩ := reconstruct_eq_some hs
  simp only at hfit hi ⊢
  have hown := owners_eq_singleton hmem hdis (a := seg.base + w.offset + i)
    (by omega) (by omega)
  have hlt : w.offset + i < seg.bytes.length := by omega
  simp only [Memory.readByte?, Memory.ofReader, Process.Region.imageByte, hown,
    Process.LPS.Segment.byteAt, PackedNat.getByte_of_ofListLE? hv, List.getElem?_map,
    List.getElem?_take, List.getElem?_drop, ite_eq_left hi,
    show seg.base + w.offset + i - seg.base = w.offset + i by omega,
    List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]

theorem agrees_window {image : Process.LPS.Image} {seg : Process.LPS.Segment}
    (hmem : seg ∈ image.segments) (hdis : image.segments.Pairwise Process.LPS.ELFImage.Disjoint)
    (hbytes : seg.bytes.length = seg.size)
    {w : Span.Relative} {s : Span.Absolute} (hs : w.reconstruct ⟨seg.base, seg.size⟩ = some s)
    {v : PackedNat (8 * s.length)}
    (hv : PackedNat.ofListLE?
      (((seg.bytes.drop w.offset).take w.length).map fun b => UInt8.ofNat b.toNat) = some v) :
    (Memory.ofReader (Process.Region.imageByte image)).Agrees s v ∧
      (Memory.ofReader (Process.Region.imageByte image)).readPacked? s = some v := by
  have h : (Memory.ofReader (Process.Region.imageByte image)).Agrees s v :=
    (Memory.agrees_iff _ s v).mpr fun i hi => readByte?_window hmem hdis hbytes hs hv hi
  exact ⟨h, (Memory.readPacked?_eq_some_iff _ s v).mpr h⟩

theorem load_agrees_window {isa : Process.LPS.UserIsa} {policy : Process.LPS.ELFImage.Policy}
    {file : Formats.ELF.Bytes} {image : Process.LPS.Image}
    (hload : Process.LPS.ELFImage.load isa policy file = some image)
    {seg : Process.LPS.Segment} (hmem : seg ∈ image.segments)
    {w : Span.Relative} {s : Span.Absolute} (hs : w.reconstruct ⟨seg.base, seg.size⟩ = some s)
    {v : PackedNat (8 * s.length)}
    (hv : PackedNat.ofListLE?
      (((seg.bytes.drop w.offset).take w.length).map fun b => UInt8.ofNat b.toNat) = some v) :
    (Memory.ofReader (Process.Region.imageByte image)).Agrees s v ∧
      (Memory.ofReader (Process.Region.imageByte image)).readPacked? s = some v := by
  obtain ⟨records, parsed, rfl⟩ := Process.LPS.ELFImage.load_correspondence hload
  exact agrees_window hmem (Process.LPS.ELFImage.parsed_segments_disjoint parsed)
    (Process.LPS.ELFImage.parsed_segment_wellformed parsed hmem).1 hs hv

theorem load_window_bss {isa : Process.LPS.UserIsa} {policy : Process.LPS.ELFImage.Policy}
    {file : Formats.ELF.Bytes} {image : Process.LPS.Image}
    (hload : Process.LPS.ELFImage.load isa policy file = some image)
    {ph : Formats.ELF.ProgramHeader}
    (hmem : Process.LPS.ELFImage.segment file ph ∈ image.segments)
    (inside : ph.offset + ph.fileSize ≤ file.size)
    {w : Span.Relative} {s : Span.Absolute}
    (hs : w.reconstruct ⟨ph.virtualAddress, ph.memorySize⟩ = some s)
    {v : PackedNat (8 * s.length)}
    (hv : PackedNat.ofListLE? ((((Process.LPS.ELFImage.segment file ph).bytes.drop w.offset).take
      w.length).map fun b => UInt8.ofNat b.toNat) = some v)
    {i : Nat} (hi : i < s.length) (hbss : ph.fileSize ≤ w.offset + i) :
    v.getByte i = 0 ∧
      (Memory.ofReader (Process.Region.imageByte image)).readByte? (s.start + i) = some 0 := by
  obtain ⟨records, parsed, rfl⟩ := Process.LPS.ELFImage.load_correspondence hload
  have hlane := readByte?_window hmem (Process.LPS.ELFImage.parsed_segments_disjoint parsed)
    (Process.LPS.ELFImage.parsed_segment_wellformed parsed hmem).1 hs hv hi
  have hzero : v.getByte i = 0 := by
    obtain ⟨hfit, rfl⟩ := reconstruct_eq_some hs
    simp only at hfit hi
    rw [PackedNat.getByte_of_ofListLE? hv, List.getElem?_map, List.getElem?_take, ite_eq_left hi,
      List.getElem?_drop, Process.LPS.ELFImage.segment_bss_byte inside hbss (by omega)]
    rfl
  exact ⟨hzero, hzero ▸ hlane⟩

theorem not_agrees_of_owners_ne_one {image : Process.LPS.Image} {s : Span.Absolute} {i : Nat}
    (hi : i < s.length)
    (hown : (image.segments.filter fun t =>
      t.base ≤ s.start + i && s.start + i < t.base + t.size).length ≠ 1)
    (v : PackedNat (8 * s.length)) :
    ¬ (Memory.ofReader (Process.Region.imageByte image)).Agrees s v := by
  intro h
  have hl := (Memory.agrees_iff _ s v).mp h i hi
  revert hl
  simp only [Memory.readByte?, Memory.ofReader, Process.Region.imageByte]
  split
  · rename_i heq; rw [heq] at hown; simp at hown
  · simp

end Silmaril.Proofs.Process.Region.ImageAgrees
