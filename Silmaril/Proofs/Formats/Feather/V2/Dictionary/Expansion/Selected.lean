module

public import Silmaril.Formats.Feather.V2.Dictionary.Expansion.Defs
import Silmaril.Proofs.Formats.Feather.V2.Dictionary.Expansion.Column
import Silmaril.Formats.Feather.V2.Dictionary.Records.Thms
import Silmaril.Formats.Feather.V2.Dictionary.Framing.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Dictionary.Expansion

open Silmaril.Formats
open Arrow.Dictionary (Field BatchMessage)
open Arrow.Dictionary.File
open Arrow.Dictionary.Stream (Batch DictionaryValues Error Indices referenceCell referenceExpand int32?)
open Arrow.Dictionary.Stream.Internal (expandCell expandFrom readRecord readColumn indexField)
open Silmaril.Formats.Feather.V2.Dictionary
open Silmaril.Formats.Feather.V2.Dictionary.Expansion
open Updates (Entry)

variable {dict : DictionaryValues} {xs : Indices} {i : Nat} {e : Error}

private theorem cell_ok {x : Option Int32} (ok : (referenceCell dict x).isSome = true) :
    ∃ v, expandCell dict.toArray i x = .ok v := by
  cases x with
  | none => exact ⟨none, rfl⟩
  | some x =>
    simp only [referenceCell] at ok
    split at ok
    · contradiction
    · rename_i sign
      obtain ⟨v, h⟩ := Option.isSome_iff_exists.mp ok
      exact ⟨v, by simp only [expandCell, ite_eq_right sign, List.getElem?_toArray, h]⟩

public theorem first_error (bad : FirstBad dict i xs e) :
    expandFrom dict.toArray xs i = .error e := by
  induction bad with
  | negative sign =>
    simp [expandFrom, List.zipIdx_cons, List.mapM_cons, expandCell, sign, bind, Except.bind]
  | past sign bound =>
    simp only [expandFrom, List.zipIdx_cons, List.mapM_cons, expandCell, ite_eq_right (not_lt.mpr sign),
      List.getElem?_toArray, List.size_toArray,
      List.getElem?_eq_none bound, bind, Except.bind]
  | @next i x xs e ok _ ih =>
    obtain ⟨v, read⟩ := cell_ok (i := i) ok
    unfold expandFrom at ih ⊢
    simp only [List.zipIdx_cons, List.mapM_cons, read, ih, bind, Except.bind]

variable {lim : Limits} {input : KBytes} {start rows : Nat} {f : Field} {m : BatchMessage}

public theorem batch_eq {r : Except Error Batch} (wf : input.wf = true)
    (aligned : start % 8 = 0) (padded : m.bodyLength % 8 = 0) (extent : start + m.bodyLength ≤ input.len)
    (allow : m.metadata.rowCount ≤ rows) (h : BatchAt lim.ipc input start f m dict r) :
    readRecord lim input start f dict.toArray rows m = r := by
  have eq : readRecord lim input start f dict.toArray rows m =
      ((readColumn lim input start m (indexField f)).map (List.map int32?)).bind
        (fun xs => (expandFrom dict.toArray xs 0).map (Batch.mk xs)) := by
    rw [readRecord, ite_eq_right (Nat.not_lt.mpr allow)]
    cases readColumn .. with
    | error => rfl
    | ok column =>
      simp only [bind, Except.bind, Except.map]
      cases expandFrom .. <;> rfl
  rw [eq]
  cases h with
  | column bad => rw [column_eq wf aligned padded extent bad]; rfl
  | index col err =>
    rw [column_eq wf aligned padded extent col]
    simp [Except.bind, first_error err, Except.map]
  | @valid xs ys col lookup =>
    have read := Arrow.Dictionary.Stream.expand_reference dict xs 0
    rw [lookup] at read
    have expanded : expandFrom dict.toArray xs 0 = .ok ys := by
      cases h : expandFrom dict.toArray xs 0 <;> simp_all [Except.toOption]
    rw [column_eq wf aligned padded extent col]
    simp [Except.bind, expanded, Except.map]

variable {limits : Delta.Limits} {foot : Arrow.Dictionary.DeltaFileFooter}
  {base : Entry} {adds headers : List Entry} {budget : Delta.Internal.Budget} {left : Nat}
  {values₀ : DictionaryValues} {vs : List DictionaryValues}

private theorem at_header (w : Framing.FileAt limits input foot)
    (records : Records.Replay limits.file.ipc input foot.field 0 limits.file.totalRows foot.records
      (.ok (headers, left))) {d : Arrow.FileBlock} (mem : (d, m) ∈ headers)
    {r : Except Error Batch}
    (body : BatchAt limits.file.ipc input (d.offset + d.metadataLength) foot.field m dict r) :
    readRecord limits.file input (d.offset + d.metadataLength) foot.field dict.toArray limits.file.totalRows m = r := by
  obtain ⟨member, before, _, size, _⟩ := Records.located w records mem
  obtain ⟨_, off, _, md, pad, _⟩ := Framing.windows w (b := d) (by simp [member])
  have limit := (Records.charges records).2
  have cut : m.metadata.rowCount ∈ Records.cuts headers := List.mem_map.mpr ⟨_, mem, rfl⟩
  obtain ⟨pre, post, split⟩ := List.append_of_mem cut
  rw [split, List.sum_append, List.sum_cons] at limit
  have endFile := w.span.extent
  unfold Arrow.FileBlock.endOffset at before
  exact batch_eq w.span.source (by omega) (by omega) (by omega) (by omega) body

public theorem selected (w : Framing.FileAt limits input foot)
    (updates : Updates.Replay limits.file.ipc input foot.field false 0 (Updates.initial limits)
      (foot.base :: foot.deltas) (.ok (base :: adds, budget)))
    (records : Records.Replay limits.file.ipc input foot.field 0 limits.file.totalRows foot.records
      (.ok (headers, left)))
    (values : Payload.ValuesAt limits.file.ipc input base values₀)
    (more : List.Forall₂ (Payload.ValuesAt limits.file.ipc input) adds vs) :
    ∃ ix, Delta.readIndex limits input = .ok ix ∧ ix.footer = foot ∧
      ix.recordIndex.records.map Records.entry = headers ∧ ix.dictionary.toList = values₀ ++ vs.flatten ∧
      ∀ n r, SelectionAt limits.file.ipc input foot.field (values₀ ++ vs.flatten) headers[n]? r →
        ix.readBatchAt n = r := by
  obtain ⟨ix, _, op, _, footer, _, _, _, order, dict⟩ := Records.opened w updates records values more
  refine ⟨ix, op, footer, order, dict, ?_⟩
  intro n r h
  unfold Delta.Index.readBatchAt RecordIndex.readBatchAt
  have pos : headers[n]? = ix.recordIndex.records[n]?.map Records.entry := by
    rw [← order, List.getElem?_map]
  cases atN : ix.recordIndex.records[n]? with
  | none =>
    simp only [atN, Option.map_none] at pos
    rw [pos] at h
    cases h
    rfl
  | some rec =>
    simp only [atN, Option.map_some, Records.entry] at pos
    have mem := List.mem_of_getElem? pos
    rw [pos] at h
    cases h with
    | @present _ _ result body =>
      have read := at_header w records mem body
      have arr : ix.recordIndex.dictionary = (values₀ ++ vs.flatten).toArray := by
        rw [← dict, Array.toArray_toList]; rfl
      simp only [Option.mapM, RecordIndex.readRecord, arr, footer, read]
      cases result <;> rfl

end Silmaril.Proofs.Formats.Feather.V2.Dictionary.Expansion
