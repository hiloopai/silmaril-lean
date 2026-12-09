module

public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Defs
import Silmaril.Formats.Parquet.Page.Header.Wire.Thms
import Init.Omega

namespace Silmaril.Proofs.Formats.Parquet.Page.HeaderWire.Chain

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.Page
open Silmaril.Formats.Parquet.Page.HeaderWire

private theorem fileBytes_toList (source : Bytes) (start stop : Nat) :
    (Footer.fileBytes source start stop).toList = sourceSlice source start stop := by
  simp [Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, sourceSlice]

private theorem sourceSlice_append (source : Bytes) {start middle stop : Nat}
    (first : start ≤ middle) (second : middle ≤ stop) :
    sourceSlice source start stop =
      sourceSlice source start middle ++ sourceSlice source middle stop := by
  simp only [sourceSlice]
  rw [show stop - start = (middle - start) + (stop - middle) by omega, List.take_add,
    List.drop_drop, show start + (middle - start) = middle by omega]

private theorem sourceSlice_length (source : Bytes) {start stop : Nat} (le : start ≤ stop)
    (inside : stop ≤ source.length) : (sourceSlice source start stop).length = stop - start := by
  simp [sourceSlice]
  omega

public theorem readPage_wire {limits : Limits} {source : Bytes} {chunk : Footer.Span}
    {cursor : Nat} {frame : Frame} (inSource : chunk.stop ≤ source.length)
    (wire : WireFrame limits source chunk cursor frame) :
    readPage limits source chunk cursor = .ok frame := by
  obtain ⟨⟨chunkStart, headerStart, progress, adjacent, width, chunkStop⟩, headerWire, budget⟩ :=
    wire
  obtain ⟨value, ⟨hStart, hStop⟩, ⟨pStart, pStop⟩⟩ := frame
  simp only at headerStart progress adjacent width chunkStop headerWire budget
  subst headerStart adjacent
  have windowStop : hStop ≤ headerWindowStop limits chunk hStart := by
    simp [headerWindowStop]; omega
  have window : Footer.fileBytes source hStart (headerWindowStop limits chunk hStart) =
      Bytes.ofList (sourceSlice source hStart hStop ++
        sourceSlice source hStop (headerWindowStop limits chunk hStart)) := by
    apply Bytes.ext
    rw [fileBytes_toList, Bytes.toList_ofList, ← sourceSlice_append source (by omega) windowStop]
  have read := readHeaderPrefix_wire
    (rest := sourceSlice source hStop (headerWindowStop limits chunk hStart)) headerWire
  rw [sourceSlice_length source (by omega) (by omega)] at read
  have bounds : chunk.start ≤ hStart ∧ hStart < chunk.stop ∧ chunk.stop ≤ source.length :=
    ⟨chunkStart, by omega, inSource⟩
  have fits : ¬ chunk.stop < hStart + (hStop - hStart) + value.compressedSize := by omega
  simp only [readPage, bounds, ite_false, window, read, Except.mapError,
    bind, Except.bind, fits, pure, Except.pure]
  simp only [show hStart + (hStop - hStart) = hStop by omega, width]
  rfl

private theorem go_wire {limits : Limits} {source : Bytes} {chunk : Footer.Span}
    (inSource : chunk.stop ≤ source.length) {cursor stop : Nat} {frames : List Frame}
    (chain : WireChain limits source chunk cursor stop frames) (ends : stop = chunk.stop) :
    ∀ {budget : Nat} (acc : List Frame), frames.length ≤ budget →
      readChunk.go limits source chunk budget cursor acc = .ok (acc.reverse ++ frames) := by
  induction chain with
  | nil cursor =>
    intro budget acc _
    subst ends
    unfold readChunk.go
    simp
  | cons here next ih =>
    rename_i start _ frame rest
    intro budget acc count
    have within := here.within
    have notDone : start ≠ chunk.stop := by
      have := within.headerProgress
      have := within.adjacent
      have := within.chunkStop
      have := within.payloadWidth
      omega
    match budget, count with
    | budget + 1, count =>
      unfold readChunk.go
      simp only [notDone, ite_false, readPage_wire inSource here]
      rw [ih ends (frame :: acc) (by simpa using count)]
      simp

public theorem readChunk_wire {limits : Limits} {source : Bytes} {chunk : Footer.Span}
    {frames : List Frame} (framed : ChunkFrames limits source chunk frames) :
    readChunk limits source chunk = .ok frames := by
  obtain ⟨ordered, inSource, count, chain⟩ := framed
  simp only [readChunk, ordered, inSource, and_self, ite_true]
  simpa using go_wire inSource chain rfl [] count

public theorem wireChain_chain {limits : Limits} {source : Bytes} {chunk : Footer.Span}
    {start stop : Nat} {frames : List Frame} (chain : WireChain limits source chunk start stop frames) :
    Chain chunk start stop frames := by
  induction chain with
  | nil cursor => exact .nil cursor
  | cons here _ ih => exact .cons here.within ih

public theorem chunkFrames_unique {limits : Limits} {source : Bytes} {chunk : Footer.Span}
    {frames frames' : List Frame} (framed : ChunkFrames limits source chunk frames)
    (framed' : ChunkFrames limits source chunk frames') : frames = frames' := by
  have same := (readChunk_wire framed).symm.trans (readChunk_wire framed')
  exact Except.ok.inj same

end Silmaril.Proofs.Formats.Parquet.Page.HeaderWire.Chain
