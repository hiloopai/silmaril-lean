module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Converse.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Converse.Thms
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Converse

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody
open Silmaril.Formats.Parquet.FlatColumn.Expanded
open Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

private theorem mapM_forall₂ {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
      List.Forall₂ (fun a b => f a = .ok b) l r
  | [], r, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .nil
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => simp [ha, bind, Except.bind] at h
    | ok b =>
      cases hl : l.mapM f with
      | error e => simp [ha, hl, bind, Except.bind] at h
      | ok bs =>
        simp only [ha, hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact .cons ha (mapM_forall₂ hl)

private theorem pageMeta_v2 {header : Page.Header} {m : PageMeta}
    (meta' : pageMeta header = some m) :
    ∃ data, header.kind = .dataV2 data := by
  unfold pageMeta at meta'
  split at meta'
  · rename_i data kind
    exact ⟨data, kind⟩
  · cases meta'

private theorem framesV2_of_related
    {t : Lossless.Table Lossless.Bytes Int} {codecId : Int}
    {source : Silmaril.Formats.Bytes}
    {frames : List Page.Frame} {pages : List (List (Option Int32))}
    (related : List.Forall₂ (FramePage t codecId source) frames pages) :
    Page.HeaderWire.FramesV2 frames := by
  intro frame mem
  induction related with
  | nil => cases mem
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · obtain ⟨m, hm, -⟩ := head
      exact pageMeta_v2 hm
    · exact ih tail

private theorem read_sound_frames
    {t : Lossless.Table Lossless.Bytes Int} {ε : Type}
    (C : Checked t ε) {limits : ScalarPage.Limits} {framing : Page.Limits}
    {codecId : Int} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat} {slots : List (Option Int32)}
    (h : readRequiredV2Chunk C limits framing codecId source chunk numRows = .ok slots) :
    ∃ (frames : List Page.Frame) (pages : List (List (Option Int32))),
      Page.readChunk framing source chunk = .ok frames ∧
      List.Forall₂ (FramePage t codecId source) frames pages ∧
      slots = pages.flatten ∧ slots.length = numRows := by
  unfold readRequiredV2Chunk at h
  split at h
  · cases h
  · rename_i frames hframes
    split at h
    · cases h
    · rename_i pages hpages
      split at h
      · rename_i hlen
        cases h
        exact ⟨frames, pages, hframes,
          (mapM_forall₂ hpages).imp
            (fun frame _ hr => readFrame_sound C limits codecId source frame hr), rfl, hlen⟩
      · cases h

/-- A successful required V2 read on admitted header windows is source-bound. -/
public theorem read_sound_bytes
    {t : Lossless.Table Lossless.Bytes Int} {ε : Type}
    (C : Checked t ε) {limits : ScalarPage.Limits} {framing : Page.Limits}
    {codecId : Int} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat} {slots : List (Option Int32)}
    (h : readRequiredV2Chunk C limits framing codecId source chunk numRows = .ok slots)
    (admitted : HeadersAdmitted framing source chunk) :
    ChunkBytes t codecId framing source chunk numRows slots := by
  obtain ⟨frames, pages, run, related, hslots, hlen⟩ := read_sound_frames C h
  refine ⟨frames, pages, ?_, related, hslots, hlen⟩
  exact Page.HeaderWire.chunkFrames_of_readChunk run
    (admitted frames run) (framesV2_of_related related)

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Converse
