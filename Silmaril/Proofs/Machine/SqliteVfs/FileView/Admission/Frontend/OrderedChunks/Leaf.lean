module

public import Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.Defs
public import Silmaril.Machine.SqliteVfs.FileView.Admission.VdbeLeaf.Defs
public import Silmaril.Machine.SqliteVfs.ReadSplit.Fragments.ReferenceSnapshot.AgreeingViews.Defs
import Silmaril.Machine.SqliteVfs.ReadSplit.Fragments.ReferenceSnapshot.AgreeingViews.OrderedChunks.Thms
import Silmaril.Machine.SqliteVfs.ReadSplit.Fragments.ReferenceSnapshot.AgreeingViews.Thms
import Silmaril.Machine.SqliteVfs.ReadSplit.Fragments.ReferenceSnapshot.Thms
import Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.Thms
import Silmaril.Machine.SqliteVfs.FileView.Admission.Thms
import Silmaril.Formats.Sqlite.File.Thms
import Silmaril.Formats.Sqlite.File.View.Materialize.Thms
import Silmaril.Formats.Sqlite.TableLeaf.Materialize.Thms

public section

namespace Silmaril.Proofs.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks

open Silmaril.Formats.Sqlite
open Silmaril.Machine.SqliteVfs
open Silmaril.Machine.SqliteVfs.ReadSplit.Fragments (readFragments fragmentRequests)
open Silmaril.Machine.SqliteVfs.ReadSplit.Fragments.ReferenceSnapshot.AgreeingViews (ReadsAgreeingViews)
open Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend (query)
open _root_.Silmaril.Machine.SqliteVfs.FileView.Admission.VdbeLeaf (btreeHeaderOffset)

private theorem two_chunk_places (left right : Bytes × Nat × List Nat)
    (earlier : List (Bytes × Nat × List Nat)) (part : Bytes × Nat × List Nat)
    (later : List (Bytes × Nat × List Nat))
    (shape : [left, right] = earlier ++ part :: later) :
    (earlier = [] ∧ part = left) ∨ (earlier = [left] ∧ part = right) := by
  cases earlier with
  | nil =>
    cases shape
    exact .inl ⟨rfl, rfl⟩
  | cons first earlier =>
    obtain ⟨rfl, pairTail⟩ := List.cons.inj (show [left, right] =
      first :: (earlier ++ part :: later) from shape)
    cases earlier with
    | nil =>
      cases pairTail
      exact .inr ⟨rfl, rfl⟩
    | cons second earlier =>
      have impossible := (List.cons.inj (show [right] =
        second :: (earlier ++ part :: later) from pairTail)).2
      cases earlier <;> cases impossible

/-- A page of a parsed image exposes the source bytes at its file offset. -/
private theorem page_get (image : File.Image) (number : Nat) (page : File.View)
    (found : image.page? number = some page) (i : Nat) (inside : i < image.header.pageSize) :
    page.get? i = image.source.toList[(number - 1) * image.header.pageSize + i]? := by
  obtain ⟨_, _, source, start, size⟩ := File.Image.page?_spec image number page found
  have bounded := page.bounded
  rw [source, start, size] at bounded
  have within : (number - 1) * image.header.pageSize + i < image.source.data.size := by
    change _ ≤ image.source.data.size at bounded
    omega
  simp only [File.View.get?, size, inside, ↓reduceIte, source, start]
  simp only [Silmaril.Formats.Bytes.toList, Array.getElem?_toList]
  rw [getElem?_pos image.source.data _ within, getElem?_pos image.source.data.data _ within]
  rfl

/-- A full reply on a present interval of the reference returns its exact bytes. -/
private theorem present_read (bytes : Bytes) (offset count : Nat) (reply : ReadReply)
    (present : offset + count ≤ bytes.length) (result : ReadResult bytes offset count reply) :
    ∃ buffer, reply = .ok buffer ∧ buffer.length = count ∧
      ∀ i, i < count → buffer[i]? = bytes[offset + i]? := by
  obtain ⟨buffer, shape, length, values⟩ := result
  refine ⟨buffer, by simpa only [present, ↓reduceIte] using shape, length, fun i inside => ?_⟩
  rw [values i inside, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- See the public header. -/
theorem ordered_chunk_reads_leaf_query {State : Type} (handler : Handler State)
    (view : State → Bytes) (handle : Handle) (start : State)
    {source : Silmaril.Formats.Bytes} {image : File.Image} {number : Nat} {page : File.View}
    (parsed : File.parse? source = some image) (found : image.page? number = some page)
    (left right : Bytes) (first second : Nat) (split : first + second = image.header.pageSize)
    (leftAgrees : ∀ i, i < first →
      image.source.toList[(number - 1) * image.header.pageSize + i]? =
        left[(number - 1) * image.header.pageSize + i]?)
    (rightAgrees : ∀ i, i < second →
      image.source.toList[(number - 1) * image.header.pageSize + first + i]? =
        right[(number - 1) * image.header.pageSize + first + i]?)
    (leftRead : ReadsAgreeingViews handler view left handle start
      ((number - 1) * image.header.pageSize) [first])
    (rightRead : ReadsAgreeingViews handler view right handle
      (handler start (.read handle ((number - 1) * image.header.pageSize : Nat) first)).2
      ((number - 1) * image.header.pageSize + first) [second]) :
    let offset := (number - 1) * image.header.pageSize
    let firstCall := handler start (.read handle offset first)
    let secondCall := handler firstCall.2 (.read handle (offset + first : Nat) second)
    let result := readFragments handler handle start offset first [second]
    let base := btreeHeaderOffset number
    (0 < first ∧ 0 < second ∧ ReadRange offset first ∧ ReadRange (offset + first : Nat) second) ∧
      result.file = secondCall.2 ∧
      Trace.Valid handler start result.trace result.file ∧
      result.trace.map Exchange.request = fragmentRequests handle offset [first, second] ∧
      ∃ head tail, firstCall.1 = .ok head ∧ secondCall.1 = .ok tail ∧
        result.reply = some (.ok (head ++ tail)) ∧
        (head ++ tail).length = image.header.pageSize ∧
        (∀ i, i < image.header.pageSize → (head ++ tail)[i]? = page.get? i) ∧
        ∀ sql, query (File.View.ofBytes (Silmaril.Formats.Bytes.ofList (head ++ tail))) base sql =
          query page base sql := by
  intro offset firstCall secondCall result base
  let reference := image.source.toList
  obtain ⟨_, _, sourceEq, startEq, lengthEq⟩ := File.Image.page?_spec image number page found
  have fits : offset + image.header.pageSize ≤ reference.length := by
    have bounded := page.bounded
    rw [sourceEq, startEq, lengthEq] at bounded
    simpa only [reference, Silmaril.Formats.Bytes.length_toList] using bounded
  let firstChunk : Bytes × Nat × List Nat := (left, first, [])
  let secondChunk : Bytes × Nat × List Nat := (right, second, [])
  have ordered :=
    ReadSplit.Fragments.ReferenceSnapshot.AgreeingViews.OrderedChunks.readsAgreeingViews_iff_of_ordered_chunk_references
      handler view reference handle start offset [firstChunk, secondChunk] (by
        intro earlier ref count rest later shape
        rcases two_chunk_places firstChunk secondChunk earlier (ref, count, rest) later shape with
          ⟨rfl, same⟩ | ⟨rfl, same⟩
        · simp only [firstChunk, Prod.mk.injEq] at same
          obtain ⟨rfl, rfl, rfl⟩ := same
          simpa only [List.flatMap_nil, List.sum_nil, Nat.add_zero] using leftAgrees
        · simp only [secondChunk, Prod.mk.injEq] at same
          obtain ⟨rfl, rfl, rfl⟩ := same
          simpa only [firstChunk, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero] using rightAgrees)
  have whole : ReadsAgreeingViews handler view reference handle start offset [first, second] := by
    have joined := ordered.mpr (by
      intro earlier ref count rest later shape
      rcases two_chunk_places firstChunk secondChunk earlier (ref, count, rest) later shape with
        ⟨rfl, same⟩ | ⟨rfl, same⟩
      · simp only [firstChunk, Prod.mk.injEq] at same
        obtain ⟨rfl, rfl, rfl⟩ := same
        simpa only [List.flatMap_nil, List.sum_nil, Nat.add_zero] using leftRead
      · simp only [secondChunk, Prod.mk.injEq] at same
        obtain ⟨rfl, rfl, rfl⟩ := same
        simp only [firstChunk, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.sum_cons,
          List.sum_nil, Nat.add_zero]
        exact rightRead)
    simpa only [firstChunk, secondChunk, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.append_nil] using joined
  have firstPositive : 0 < first := whole.1
  have secondPositive : 0 < second := whole.2.2.2.1
  have snapshot :=
    ReadSplit.Fragments.ReferenceSnapshot.AgreeingViews.readsSnapshot_of_agreeing_views
      handler view reference handle start offset [first, second] whole
  have contract :=
    ReadSplit.Fragments.ReferenceSnapshot.read_fragments_snapshot_contract
      handler reference handle start offset first [second] snapshot
  obtain ⟨head, headReply, headLength, headValues⟩ :=
    present_read reference offset first firstCall.1 (by omega) snapshot.1
  obtain ⟨tail, tailReply, tailLength, tailValues⟩ :=
    present_read reference (offset + first) second secondCall.1 (by omega) snapshot.2.1
  have merged : result.reply = some (.ok (head ++ tail)) := by
    change (readFragments handler handle start offset first [second]).reply = _
    simp only [readFragments]
    simp only [firstCall, secondCall] at headReply tailReply
    rw [tailReply, headReply]
    rfl
  have values : ∀ i, i < image.header.pageSize → (head ++ tail)[i]? = page.get? i := by
    intro i inside
    rw [page_get image number page found i inside]
    by_cases early : i < first
    · rw [List.getElem?_append_left (by omega), headValues i early]
    · rw [List.getElem?_append_right (by omega), headLength,
        tailValues (i - first) (by omega)]
      congr 1
      omega
  have length : (head ++ tail).length = page.length := by
    simp only [List.length_append, headLength, tailLength, lengthEq, split]
  have admitted := FileView.Admission.parsed_image_page_admitted handle parsed found
  have range := admitted.2
  simp only [ReadRange, PageRead.Page.offset] at range
  obtain ⟨_, _, countBound, endBound⟩ := range
  refine ⟨⟨firstPositive, secondPositive, ?_, ?_⟩, rfl, contract.2.1, contract.2.2,
    head, tail, headReply, tailReply, merged, length.trans lengthEq, values, ?_⟩
  · simp only [ReadRange, offset]
    omega
  · simp only [ReadRange, offset]
    omega
  · intro sql
    apply FileView.Admission.Frontend.query_eq_of_leaf_decode
    rw [File.View.ofList_eq_materialize page (head ++ tail) length
      (fun i inside => values i (lengthEq ▸ inside))]
    exact TableLeaf.read_materialized page base

end Silmaril.Proofs.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks
