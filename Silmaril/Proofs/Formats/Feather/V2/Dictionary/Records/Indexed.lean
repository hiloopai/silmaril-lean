module

public import Silmaril.Formats.Feather.V2.Dictionary.Records.Defs
import Silmaril.Proofs.Formats.Feather.V2.Dictionary.Records.Replay
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Feather.V2.Dictionary.Framing.Thms
import Silmaril.Formats.Feather.V2.Dictionary.Updates.Thms
import Silmaril.Formats.Feather.V2.Dictionary.Payload.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Dictionary.Records

open Silmaril.Formats
open Arrow.Dictionary.File
open Arrow.Dictionary.Stream (DictionaryValues)
open Delta.Internal (Budget checkUpdate checkDeltas readIndexed)
open Silmaril.Formats.Feather.V2.Dictionary
open Silmaril.Formats.Feather.V2.Dictionary.Records
open Updates (Entry)

variable {limits : Delta.Limits} {input : KBytes} {foot : Arrow.Dictionary.DeltaFileFooter}
  {base : Entry} {adds headers : List Entry} {budget : Budget} {left : Nat}
  {xs : DictionaryValues} {vs : List DictionaryValues}

private theorem public_eq (w : Framing.FileAt limits input foot) :
    Delta.readIndex limits input = readIndexed limits input w.span w.trailer.wire := by
  rw [Delta.readIndex, Framing.open_eq w.trailer]
  rfl

public theorem opened (w : Framing.FileAt limits input foot)
    (updates : Updates.Replay limits.file.ipc input foot.field false 0 (Updates.initial limits)
      (foot.base :: foot.deltas) (.ok (base :: adds, budget)))
    (records : Replay limits.file.ipc input foot.field 0 limits.file.totalRows foot.records
      (.ok (headers, left)))
    (values : Payload.ValuesAt limits.file.ipc input base xs)
    (more : List.Forall₂ (Payload.ValuesAt limits.file.ipc input) adds vs) :
    ∃ ix, readIndexed limits input w.span w.trailer.wire = .ok ix ∧
      Delta.readIndex limits input = .ok ix ∧ ix.span = w.span ∧ ix.footer = foot ∧
      ix.schemaEnd = 16 + w.size ∧ Updates.entry ix.base = base ∧ ix.deltas.map Updates.entry = adds ∧
      ix.recordIndex.records.map entry = headers ∧ ix.dictionary.toList = xs ++ vs.flatten := by
  obtain ⟨_, footer, schema, layout, eos⟩ := Framing.structural w
  obtain ⟨v, _⟩ := Framing.vector w.trailer w.footer
  obtain ⟨u, n, us, one, many, first, rest, val, dec, _, final, load, dict⟩ :=
    Payload.chain v updates values more
  obtain ⟨rs, read, exactRecords⟩ := accepted w.span.source records
  rw [public_eq w]
  unfold readIndexed
  split
  · simp_all
  · rename_i f h
    have same := Except.ok.inj (h.symm.trans footer)
    subst f
    unfold Updates.initial at one
    simp only [schema, layout, eos, one, many, read, dec, load, Except.mapError,
      bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, first, rest, exactRecords, dict⟩

public theorem opening_error {e : Arrow.Dictionary.File.OpenError} (w : Framing.FileAt limits input foot)
    (updates : Updates.Replay limits.file.ipc input foot.field false 0 (Updates.initial limits)
      (foot.base :: foot.deltas) (.ok (base :: adds, budget)))
    (records : Replay limits.file.ipc input foot.field 0 limits.file.totalRows foot.records (.error e)) :
    readIndexed limits input w.span w.trailer.wire = .error (.file e) ∧
      Delta.readIndex limits input = .error (.file e) := by
  obtain ⟨_, footer, schema, layout, eos⟩ := Framing.structural w
  obtain ⟨v, _⟩ := Framing.vector w.trailer w.footer
  have pre := Updates.preflight_eq v updates
  have read := refused w.span.source records
  rw [public_eq w, and_self]
  cases one : checkUpdate limits.file input foot.field false 0 foot.base (Updates.initial limits) with
  | error => simp [one, Except.bind, Except.map] at pre
  | ok pair =>
    obtain ⟨u, n⟩ := pair
    cases many : checkDeltas limits.file input foot.field 1 n foot.deltas with
    | error => simp [one, many, Except.bind, Except.map] at pre
    | ok us =>
      unfold readIndexed
      split
      · simp_all
      · rename_i f h
        have same := Except.ok.inj (h.symm.trans footer)
        subst f
        unfold Updates.initial at one
        simp only [schema, layout, eos, one, many, read, Except.mapError, bind, Except.bind]

public theorem located (w : Framing.FileAt limits input foot)
    (records : Replay limits.file.ipc input foot.field 0 limits.file.totalRows foot.records
      (.ok (headers, left))) {d : Arrow.FileBlock} {m : Arrow.Dictionary.BatchMessage}
    (mem : (d, m) ∈ headers) :
    d ∈ foot.records ∧ d.endOffset + 8 ≤ w.span.start ∧ m.kind = .record ∧
      m.bodyLength = d.bodyLength ∧
      Arrow.Dictionary.Stream.MessageWire limits.file input d.offset (d.metadataLength - 8) m := by
  have member : d ∈ foot.records := by
    rw [← (charges records).1]
    exact List.mem_map.mpr ⟨(d, m), mem, rfl⟩
  have bound := (Framing.windows w (b := d) (by simp [member])).2.2.2.2.2.1
  obtain ⟨rs, _, same⟩ := accepted w.span.source records
  rw [← same] at mem
  obtain ⟨b, _, eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact ⟨member, bound, b.kind, b.block.bodyLength, b.block.wire w.span.source⟩

end Silmaril.Proofs.Formats.Feather.V2.Dictionary.Records
