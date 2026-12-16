module

public import Silmaril.Formats.Feather.V2.Dictionary.Traversal.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Feather.V2.Dictionary.Expansion.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Dictionary.Traversal

open Silmaril.Formats
open Arrow.Dictionary (Field BatchMessage)
open Arrow.Dictionary.File
open Arrow.Dictionary.File.Internal (observePrefix observePrefix_indexed)
open Arrow.Dictionary.Stream (Batch DictionaryValues referenceExpand)
open Silmaril.Formats.Feather.V2.Dictionary
open Silmaril.Formats.Feather.V2.Dictionary.Traversal
open Updates (Entry)

private theorem terminal_ne {ε β : Type} (e : Option ε) (b : β) :
    terminal e ≠ .ok (some b) := by
  cases e <;> simp [terminal]

public theorem prefix_iff {α ε β : Type} (read : α → Except ε β) (rs : List α)
    (bs : List β) (stop : Option ε) :
    observePrefix read rs = (bs, stop) ↔
      (∀ i, i < bs.length → rs[i]?.mapM read = .ok bs[i]?) ∧
      rs[bs.length]?.mapM read = terminal stop := by
  have facts := observePrefix_indexed read rs
  generalize h : observePrefix read rs = obs at facts ⊢
  obtain ⟨ys, endAt⟩ := obs
  obtain ⟨good, full, failed⟩ := facts
  have last : rs[ys.length]?.mapM read = terminal endAt := by
    cases endAt with
    | none => simpa [terminal] using full rfl ys.length
    | some e => exact failed e rfl
  constructor
  · intro eq
    cases eq
    exact ⟨good, last⟩
  · rintro ⟨ok, finish⟩
    have len : ys.length = bs.length := by
      rcases Nat.lt_trichotomy ys.length bs.length with lt | eq | gt
      · have clash := last.symm.trans (ok _ lt)
        rw [List.getElem?_eq_getElem lt] at clash
        exact False.elim (terminal_ne _ _ clash)
      · exact eq
      · have clash := finish.symm.trans (good _ gt)
        rw [List.getElem?_eq_getElem gt] at clash
        exact False.elim (terminal_ne _ _ clash)
    have eq : ys = bs := by
      apply List.ext_getElem len
      intro i hi hb
      have same := Except.ok.inj ((good i hi).symm.trans (ok i hb))
      simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hb] using same
    rw [len, finish] at last
    have ends : endAt = stop := by cases endAt <;> cases stop <;> simp_all [terminal]
    rw [eq, ends]

variable {ipc : Arrow.Limits} {input : KBytes} {f : Field} {dict : DictionaryValues}
  {headers : List Entry} {bs : List Batch} {stop : Option BatchError}

public theorem points (w : Replay ipc input f dict headers bs stop) :
    (∀ i, i < bs.length → Expansion.SelectionAt ipc input f dict headers[i]? (.ok bs[i]?)) ∧
      Expansion.SelectionAt ipc input f dict headers[bs.length]? (terminal stop) := by
  induction w with
  | done => exact ⟨by simp, .absent⟩
  | @failed d m rest cause body => exact ⟨by simp, .present (d := d) body⟩
  | @more d m rest batch bs stop body _ ih =>
    refine ⟨?_, ih.2⟩
    intro i hi
    cases i with
    | zero => exact .present (d := d) body
    | succ i => exact ih.1 i (Nat.lt_of_succ_lt_succ hi)

public theorem boundary (w : Replay ipc input f dict headers bs stop) :
    (stop = none → bs.length = headers.length) ∧
      ∀ e, stop = some e → ∃ h, headers[bs.length]? = some h ∧ e.offset = h.1.offset := by
  induction w with
  | done => simp
  | failed => simp
  | more _ _ ih => simpa using ih

private theorem expanded_length {xs : Arrow.Dictionary.Stream.Indices} {ys : DictionaryValues}
    (valid : referenceExpand dict xs = some ys) : ys.length = xs.length := by
  unfold referenceExpand at valid
  induction xs generalizing ys with
  | nil => simp_all
  | cons x xs ih =>
    rw [List.mapM_cons] at valid
    cases one : Arrow.Dictionary.Stream.referenceCell dict x <;>
      cases tail : xs.mapM (Arrow.Dictionary.Stream.referenceCell dict) <;> simp_all
    rw [← valid, List.length_cons, ih]

private theorem batch_rows {start : Nat} {m : BatchMessage} {b : Batch}
    (body : Expansion.BatchAt ipc input start f m dict (.ok b)) :
    b.indices.length = m.metadata.rowCount ∧ b.values.length = m.metadata.rowCount ∧
      referenceExpand dict b.indices = some b.values := by
  cases body with
  | valid col lookup =>
    cases col with
    | valid _ l cells _ =>
      have node := l.fits.2.2.1 (Arrow.Dictionary.Stream.Internal.indexField f, l.node)
        (by simp [l.nodes])
      have len := cells.slots.length_eq
      simp only [List.length_range] at len
      exact ⟨len.symm.trans node.1, (expanded_length lookup).trans (len.symm.trans node.1), lookup⟩

public theorem cuts (w : Replay ipc input f dict headers bs stop) :
    bs.map (·.indices.length) = (Records.cuts headers).take bs.length ∧
    bs.map (·.values.length) = (Records.cuts headers).take bs.length ∧
    ∀ b ∈ bs, referenceExpand dict b.indices = some b.values := by
  induction w with
  | done => simp
  | failed => simp
  | more body _ ih =>
    obtain ⟨indices, values, lookup⟩ := batch_rows body
    simp only [Records.cuts, List.map_cons, List.length_cons, List.take_succ_cons,
      List.cons.injEq, List.forall_mem_cons] at ih ⊢
    exact ⟨⟨indices, ih.1⟩, ⟨values, ih.2.1⟩, lookup, ih.2.2⟩

variable {limits : Delta.Limits} {foot : Arrow.Dictionary.DeltaFileFooter}
  {base : Entry} {adds : List Entry} {budget : Delta.Internal.Budget} {left : Nat}
  {values₀ : DictionaryValues} {vs : List DictionaryValues}

public theorem observed (w : Framing.FileAt limits input foot)
    (updates : Updates.Replay limits.file.ipc input foot.field false 0 (Updates.initial limits)
      (foot.base :: foot.deltas) (.ok (base :: adds, budget)))
    (records : Records.Replay limits.file.ipc input foot.field 0 limits.file.totalRows foot.records
      (.ok (headers, left)))
    (values : Payload.ValuesAt limits.file.ipc input base values₀)
    (more : List.Forall₂ (Payload.ValuesAt limits.file.ipc input) adds vs)
    (bodies : Replay limits.file.ipc input foot.field (values₀ ++ vs.flatten) headers bs stop) :
    ∃ ix, Delta.readIndex limits input = .ok ix ∧ ix.footer = foot ∧
      ix.recordIndex.records.map Records.entry = headers ∧ ix.dictionary.toList = values₀ ++ vs.flatten ∧
      ix.observe = ⟨bs, stop⟩ := by
  obtain ⟨ix, loaded, footer, order, dict, select⟩ := Expansion.selected w updates records values more
  obtain ⟨ok, last⟩ := points bodies
  have walk := (prefix_iff ix.recordIndex.readRecord ix.recordIndex.records bs stop).mpr
    ⟨fun i hi => select i _ (ok i hi), select _ _ last⟩
  exact ⟨ix, loaded, footer, order, dict, by
    simp [Delta.Index.observe, RecordIndex.observe, Internal.observeRecords, walk]⟩

end Silmaril.Proofs.Formats.Feather.V2.Dictionary.Traversal
