module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Collection.Thms
public import Silmaril.Formats.Parquet.Page.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody
open Silmaril.Formats.Parquet.FlatColumn.Expanded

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

theorem readFrame_sound {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (codecId : Int) (source : Silmaril.Formats.Bytes) (frame : Page.Frame)
    {slots : List (Option Int32)} (h : readFrame C limits codecId source frame = .ok slots) :
    FramePage t codecId source frame slots := by
  unfold readFrame at h
  split at h
  · cases h
  · rename_i m hm
    cases hr : readRequiredV2 C limits codecId m.sizes m.counts (some m.isCompressed)
        (FlatColumn.frameBody source frame).toList with
    | error e => simp [hr, Except.mapError] at h
    | ok s =>
      simp only [hr, Except.mapError, Except.ok.injEq] at h
      subst h
      exact ⟨m, hm, readRequiredV2_sound C limits codecId _ _ _ _ hr⟩

theorem readRequiredV2Chunk_sound {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (framing : Page.Limits) (codecId : Int) (source : Silmaril.Formats.Bytes)
    (chunk : Footer.Span) (numRows : Nat) {slots : List (Option Int32)}
    (h : readRequiredV2Chunk C limits framing codecId source chunk numRows = .ok slots) :
    RequiredV2ChunkWith t codecId source chunk numRows slots := by
  unfold readRequiredV2Chunk at h
  split at h
  · cases h
  · rename_i frames hframes
    obtain ⟨h1, h2, chain⟩ := Page.readChunk_chain hframes
    split at h
    · cases h
    · rename_i pages hpages
      split at h
      · rename_i hlen
        cases h
        have f2 := mapM_forall₂ hpages
        exact ⟨frames, pages, h1, h2, chain,
          f2.imp (fun a _ hr => readFrame_sound C limits codecId source a hr), rfl, hlen⟩
      · cases h

theorem pages_counts {t : Lossless.Table Lossless.Bytes Int} {codecId : Int} {source : Silmaril.Formats.Bytes} :
    ∀ {frames : List Page.Frame} {pages : List (List (Option Int32))},
      List.Forall₂ (FramePage t codecId source) frames pages →
      ∃ metas : List PageMeta,
        List.Forall₂ (fun (f : Page.Frame) m => pageMeta f.value = some m) frames metas ∧
        pages.flatten.length = (metas.map (·.counts.numValues)).sum ∧
        ∀ m ∈ metas, m.counts.rows = m.counts.numValues ∧ m.counts.nulls = 0
  | [], [], .nil => ⟨[], .nil, rfl, fun _ h => by cases h⟩
  | _ :: _, _ :: _, .cons ⟨m, hm, page⟩ rest => by
    obtain ⟨metas, fm, hsum, hall⟩ := pages_counts rest
    obtain ⟨_, _, hslots⟩ := extents page
    obtain ⟨_, _, _, ⟨_, _, hnulls, hrows⟩, _⟩ := page
    refine ⟨m :: metas, .cons hm fm, ?_, ?_⟩
    · simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons, hsum, hslots]
    · intro m' hm'
      rcases List.mem_cons.mp hm' with rfl | hm'
      · exact ⟨hrows, hnulls⟩
      · exact hall m' hm'

theorem slots_counts {t : Lossless.Table Lossless.Bytes Int} {codecId : Int} {source : Silmaril.Formats.Bytes}
    {chunk : Footer.Span} {numRows : Nat} {slots : List (Option Int32)}
    (h : RequiredV2ChunkWith t codecId source chunk numRows slots) :
    ∃ (frames : List Page.Frame) (metas : List PageMeta),
      Page.Chain chunk chunk.start chunk.stop frames ∧
      List.Forall₂ (fun (f : Page.Frame) m => pageMeta f.value = some m) frames metas ∧
      slots.length = numRows ∧ (metas.map (·.counts.numValues)).sum = numRows ∧
      ∀ m ∈ metas, m.counts.rows = m.counts.numValues ∧ m.counts.nulls = 0 := by
  obtain ⟨frames, pages, _, _, chain, f2, rfl, hlen⟩ := h
  obtain ⟨metas, fm, hsum, hall⟩ := pages_counts f2
  exact ⟨frames, metas, chain, fm, hlen, hsum ▸ hlen, hall⟩

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk
