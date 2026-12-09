module

public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Converse.Defs
import Silmaril.Formats.Parquet.Page.Header.Wire.Converse.Thms
import Silmaril.Formats.Parquet.Page.Thms
import Init.Omega

namespace Silmaril.Proofs.Formats.Parquet.Page.HeaderWire.Chain.Converse

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.Page
open Silmaril.Formats.Parquet.Page.HeaderWire

private theorem fileBytes_toList (source : Bytes) (start stop : Nat) :
    (Footer.fileBytes source start stop).toList = sourceSlice source start stop := by
  simp [Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, sourceSlice]

private theorem go_length {limits : Limits} {source : Bytes} {chunk : Footer.Span} :
    ∀ {budget cursor : Nat} {reversed frames : List Frame},
      readChunk.go limits source chunk budget cursor reversed = .ok frames →
      frames.length ≤ reversed.length + budget := by
  intro budget
  induction budget with
  | zero =>
    intro cursor reversed frames run
    unfold readChunk.go at run
    split at run
    · cases run; simp
    · cases run
  | succ budget ih =>
    intro cursor reversed frames run
    unfold readChunk.go at run
    split at run
    · cases run; simp
    · simp only at run
      split at run
      · cases run
      · have := ih run
        simp at this
        omega

private theorem readChunk_length {limits : Limits} {source : Bytes} {chunk : Footer.Span}
    {frames : List Frame} (run : readChunk limits source chunk = .ok frames) :
    frames.length ≤ limits.maxPages := by
  unfold readChunk at run
  split at run
  · simpa using go_length run
  · cases run

private theorem wireFrame_of_readPage {limits : Limits} {source : Bytes} {chunk : Footer.Span}
    {cursor : Nat} {frame : Frame} (read : readPage limits source chunk cursor = .ok frame)
    (admitted : WindowAdmitted limits source chunk cursor) {data : DataV2}
    (kind : frame.value.kind = .dataV2 data) : WireFrame limits source chunk cursor frame := by
  obtain ⟨within, -⟩ := readPage_within read
  obtain ⟨_, consumed, -, -, stopEq, budget, -, headerRead⟩ := readPage_exactPrefix read
  obtain ⟨bytes, rest, split, consumedEq, wire⟩ :=
    readHeaderPrefix_converse headerRead kind admitted
  refine ⟨within, ?_, by omega⟩
  rw [within.headerStart, stopEq]
  have slice : sourceSlice source cursor (cursor + consumed) = bytes := by
    rw [fileBytes_toList] at split
    have bound := congrArg List.length split
    simp only [sourceSlice, List.length_take, List.length_append] at bound split
    simp only [sourceSlice, Nat.add_sub_cancel_left]
    have := congrArg (List.take consumed) split
    rw [List.take_take, consumedEq, List.take_left] at this
    rw [consumedEq]
    rwa [Nat.min_eq_left (by omega)] at this
  rwa [slice]

private theorem wireChain_of {limits : Limits} {source : Bytes} {chunk : Footer.Span}
    {frames : List Frame} (reads : ∀ frame ∈ frames,
      readPage limits source chunk frame.header.start = .ok frame)
    (admitted : FramesAdmitted limits source chunk frames) (v2 : FramesV2 frames) :
    ∀ {start stop : Nat}, Chain chunk start stop frames →
      WireChain limits source chunk start stop frames := by
  induction frames with
  | nil => intro start stop chain; cases chain; exact .nil _
  | cons frame rest ih =>
    intro start stop chain
    cases chain with
    | cons within next =>
      have startEq := within.headerStart
      obtain ⟨data, kind⟩ := v2 frame (by simp)
      have here := wireFrame_of_readPage (reads frame (by simp))
        (admitted frame (by simp)) kind
      rw [startEq] at here
      exact .cons here (ih (fun f m => reads f (by simp [m])) (fun f m => admitted f (by simp [m]))
        (fun f m => v2 f (by simp [m])) next)

public theorem chunkFrames_of_readChunk {limits : Limits} {source : Bytes} {chunk : Footer.Span}
    {frames : List Frame} (run : readChunk limits source chunk = .ok frames)
    (admitted : FramesAdmitted limits source chunk frames) (v2 : FramesV2 frames) :
    ChunkFrames limits source chunk frames := by
  obtain ⟨ordered, inSource, chain⟩ := readChunk_chain run
  exact ⟨ordered, inSource, readChunk_length run,
    wireChain_of (readChunk_readPage run) admitted v2 chain⟩

end Silmaril.Proofs.Formats.Parquet.Page.HeaderWire.Chain.Converse
