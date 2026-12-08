module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Defs
public import Silmaril.Formats.Parquet.Page.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody
open Silmaril.Formats.Parquet.FlatColumn.Expanded
open Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk

theorem mapM_forall₂ {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r → List.Forall₂ (fun a b => f a = .ok b) l r
  | [], r, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact .nil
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

theorem forall₂_mapM {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, List.Forall₂ (fun a b => f a = .ok b) l r → l.mapM f = .ok r
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons ha rest => by
    rw [List.mapM_cons, ha, forall₂_mapM rest]
    rfl

theorem readFrame_sound {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (codecId : Int) (source : Silmaril.Formats.Bytes) (frame : Page.Frame)
    {slots : List (Option Int32)} (h : readFrame C limits codecId source frame = .ok slots) :
    FramePage t codecId source frame slots := by
  unfold readFrame at h
  split at h
  · cases h
  · rename_i m hm
    cases hr : readOptionalV2 C limits codecId m.sizes m.counts (some m.isCompressed)
        (FlatColumn.frameBody source frame).toList with
    | error e => simp [hr, Except.mapError] at h
    | ok s =>
      simp only [hr, Except.mapError, Except.ok.injEq] at h
      subst h
      exact ⟨m, hm, readOptionalV2_sound C limits codecId _ _ _ _ hr⟩

theorem readFrame_complete {t : Lossless.Table Lossless.Bytes Int} {ε : Type} {C : Checked t ε}
    {admit : Payload.Bounds → Int → Prop} (complete : C.CompleteOn admit) {limits : ScalarPage.Limits}
    {codecId : Int} {source : Silmaril.Formats.Bytes} {frame : Page.Frame} {slots : List (Option Int32)}
    (admits : ∀ m, pageMeta frame.value = some m →
      admit (limits.payloadBounds m.sizes (m.counts.repetitionBytes + m.counts.definitionBytes))
        (ScalarPage.v2Codec codecId (some m.isCompressed)))
    (h : FramePage t codecId source frame slots) :
    readFrame C limits codecId source frame = .ok slots := by
  obtain ⟨m, hm, page⟩ := h
  have r := readOptionalV2_complete complete (admits m hm) page
  unfold readFrame
  rw [hm]
  simp only [r, Except.mapError]

theorem readPages_sound {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (codecId : Int) (source : Silmaril.Formats.Bytes) (frames : List Page.Frame)
    (numRows : Nat) {slots : List (Option Int32)}
    (h : readPages C limits codecId source frames numRows = .ok slots) :
    ∃ pages : List (List (Option Int32)),
      List.Forall₂ (FramePage t codecId source) frames pages ∧ slots = pages.flatten ∧ slots.length = numRows := by
  unfold readPages at h
  split at h
  · cases h
  · rename_i pages hpages
    split at h
    · rename_i hlen
      cases h
      exact ⟨pages, (mapM_forall₂ hpages).imp (fun a _ hr => readFrame_sound C limits codecId source a hr), rfl, hlen⟩
    · cases h

theorem read_sound {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (framing : Page.Limits) (codecId : Int) (source : Silmaril.Formats.Bytes)
    (chunk : Footer.Span) (numRows : Nat) {slots : List (Option Int32)}
    (h : readChunk C limits framing codecId source chunk numRows = .ok slots) :
    ∃ frames, Page.readChunk framing source chunk = .ok frames ∧
      ChunkPages t codecId source chunk frames numRows slots := by
  unfold readChunk at h
  split at h
  · cases h
  · rename_i frames hframes
    obtain ⟨h1, h2, chain⟩ := Page.readChunk_chain hframes
    exact ⟨frames, hframes, h1, h2, chain, readPages_sound C limits codecId source frames numRows h⟩

theorem read_complete {t : Lossless.Table Lossless.Bytes Int} {ε : Type} {C : Checked t ε}
    {admit : Payload.Bounds → Int → Prop} (complete : C.CompleteOn admit) {limits : ScalarPage.Limits}
    {framing : Page.Limits} {codecId : Int} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {frames : List Page.Frame} {numRows : Nat} {slots : List (Option Int32)}
    (framed : Page.readChunk framing source chunk = .ok frames)
    (admits : ∀ frame ∈ frames, ∀ m, pageMeta frame.value = some m →
      admit (limits.payloadBounds m.sizes (m.counts.repetitionBytes + m.counts.definitionBytes))
        (ScalarPage.v2Codec codecId (some m.isCompressed)))
    (h : ChunkPages t codecId source chunk frames numRows slots) :
    readChunk C limits framing codecId source chunk numRows = .ok slots := by
  obtain ⟨_, _, hchain, pages, rel, rfl, hlen⟩ := h
  have each : List.Forall₂ (fun a b => readFrame C limits codecId source a = .ok b) frames pages := by
    clear hchain framed hlen
    induction rel with
    | nil => exact .nil
    | cons hab _ ih =>
      exact .cons (readFrame_complete complete (admits _ (List.mem_cons_self ..)) hab)
        (ih (fun f hf => admits f (List.mem_cons_of_mem _ hf)))
  unfold readChunk readPages
  rw [framed]
  simp only [forall₂_mapM each, hlen, ↓reduceIte]

theorem pages_counts {t : Lossless.Table Lossless.Bytes Int} {codecId : Int} {source : Silmaril.Formats.Bytes} :
    ∀ {frames : List Page.Frame} {pages : List (List (Option Int32))},
      List.Forall₂ (FramePage t codecId source) frames pages →
      ∃ metas : List PageMeta,
        List.Forall₂ (fun (f : Page.Frame) m => pageMeta f.value = some m) frames metas ∧
        pages.flatten.length = (metas.map (·.counts.numValues)).sum ∧
        pages.flatten.count none = (metas.map (·.counts.nulls)).sum ∧
        ∀ m ∈ metas, m.counts.rows = m.counts.numValues
  | [], [], .nil => ⟨[], .nil, rfl, rfl, fun _ h => by cases h⟩
  | _ :: _, _ :: _, .cons ⟨m, hm, page⟩ rest => by
    obtain ⟨metas, fm, hlen, hnull, hall⟩ := pages_counts rest
    obtain ⟨_, _, _, _, _, _, _, hsl, hsn⟩ := optional_extents page
    obtain ⟨_, _, _, ⟨_, hrows, _⟩, _⟩ := page
    refine ⟨m :: metas, .cons hm fm, ?_, ?_, ?_⟩
    · simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons, hlen, hsl]
    · simp only [List.flatten_cons, List.count_append, List.map_cons, List.sum_cons, hnull, hsn]
    · intro m' hm'
      rcases List.mem_cons.mp hm' with rfl | hm'
      · exact hrows
      · exact hall m' hm'

theorem chunk_counts {t : Lossless.Table Lossless.Bytes Int} {codecId : Int} {source : Silmaril.Formats.Bytes}
    {chunk : Footer.Span} {frames : List Page.Frame} {numRows : Nat} {slots : List (Option Int32)}
    (h : ChunkPages t codecId source chunk frames numRows slots) :
    ∃ metas : List PageMeta,
      List.Forall₂ (fun (f : Page.Frame) m => pageMeta f.value = some m) frames metas ∧
      slots.length = numRows ∧ (metas.map (·.counts.numValues)).sum = numRows ∧
      slots.count none = (metas.map (·.counts.nulls)).sum ∧
      ∀ m ∈ metas, m.counts.rows = m.counts.numValues := by
  obtain ⟨_, _, _, pages, rel, rfl, hlen⟩ := h
  obtain ⟨metas, fm, hl, hn, hall⟩ := pages_counts rel
  exact ⟨metas, fm, hlen, hl ▸ hlen, hn, hall⟩

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk
