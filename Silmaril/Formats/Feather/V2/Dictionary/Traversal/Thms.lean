module

public import Silmaril.Formats.Feather.V2.Dictionary.Traversal.Defs
import Silmaril.Proofs.Formats.Feather.V2.Dictionary.Traversal.Observe

/-! Original-byte whole-file observation for an uncompressed little-endian
IPC V5 singleton Utf8 dictionary with signed Int32 indices. The
[file rules](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1544-L1569)
recommend matching embedded order and specify footer order for dictionary
deltas. Native coverage requires contiguous blocks and preserves record order.

Opening checks all record headers and cumulative rows before decoding the
base and deltas. Observation visits that finite record list without an
additional fuel or row debit. A body failure is part of the observation
of a successfully opened file. -/

public section

namespace Silmaril.Formats.Feather.V2.Dictionary.Traversal

open Arrow.Dictionary (Field)
open Arrow.Dictionary.File
open Arrow.Dictionary.File.Internal (observePrefix)
open Arrow.Dictionary.Stream (Batch DictionaryValues referenceExpand)
open Updates (Entry)

/-- Successful indexed reads below the prefix length and the result at that
length uniquely determine the native walk. Completion requires an absent
next ordinal. An error requires no facts about later reads. -/
theorem prefix_iff {α ε β : Type} (read : α → Except ε β) (rs : List α)
    (bs : List β) (stop : Option ε) :
    observePrefix read rs = (bs, stop) ↔
      (∀ i, i < bs.length → rs[i]?.mapM read = .ok bs[i]?) ∧
      rs[bs.length]?.mapM read = terminal stop :=
  Proofs.Formats.Feather.V2.Dictionary.Traversal.prefix_iff read rs bs stop

variable {ipc : Arrow.Limits} {input : KBytes} {f : Field} {dict : DictionaryValues}
  {headers : List Entry} {bs : List Batch} {stop : Option BatchError}

/-- Independent selection evidence for the entire prefix and its terminal lookup. -/
theorem points (w : Replay ipc input f dict headers bs stop) :
    (∀ i, i < bs.length → Expansion.SelectionAt ipc input f dict headers[i]? (.ok bs[i]?)) ∧
      Expansion.SelectionAt ipc input f dict headers[bs.length]? (terminal stop) :=
  Proofs.Formats.Feather.V2.Dictionary.Traversal.points w

/-- Completion consumes the entire record vector. Otherwise the next Block locates the failure. -/
theorem boundary (w : Replay ipc input f dict headers bs stop) :
    (stop = none → bs.length = headers.length) ∧
      ∀ e, stop = some e → ∃ h, headers[bs.length]? = some h ∧ e.offset = h.1.offset :=
  Proofs.Formats.Feather.V2.Dictionary.Traversal.boundary w

/-- Both lengths retain every completed header cut, including zero. A null
index and a live index into a null entry keep their distinct indices. -/
theorem cuts (w : Replay ipc input f dict headers bs stop) :
    bs.map (·.indices.length) = (Records.cuts headers).take bs.length ∧
    bs.map (·.values.length) = (Records.cuts headers).take bs.length ∧
    ∀ b ∈ bs, referenceExpand dict b.indices = some b.values :=
  Proofs.Formats.Feather.V2.Dictionary.Traversal.cuts w

variable {limits : Delta.Limits} {foot : Arrow.Dictionary.DeltaFileFooter}
  {base : Entry} {adds : List Entry} {budget : Delta.Internal.Budget} {left : Nat}
  {values₀ : DictionaryValues} {vs : List DictionaryValues}

/-- Original file structure, headers, dictionary updates and an independent
record-body prefix determine the opened index and exact native observation.
Every batch uses the same final footer-ordered dictionary. On refusal the
suffix headers are checked, but the suffix needs no record-body evidence. -/
theorem observed (w : Framing.FileAt limits input foot)
    (updates : Updates.Replay limits.file.ipc input foot.field false 0 (Updates.initial limits)
      (foot.base :: foot.deltas) (.ok (base :: adds, budget)))
    (records : Records.Replay limits.file.ipc input foot.field 0 limits.file.totalRows foot.records
      (.ok (headers, left)))
    (values : Payload.ValuesAt limits.file.ipc input base values₀)
    (more : List.Forall₂ (Payload.ValuesAt limits.file.ipc input) adds vs)
    (bodies : Replay limits.file.ipc input foot.field (values₀ ++ vs.flatten) headers bs stop) :
    ∃ ix, Delta.readIndex limits input = .ok ix ∧ ix.footer = foot ∧
      ix.recordIndex.records.map Records.entry = headers ∧ ix.dictionary.toList = values₀ ++ vs.flatten ∧
      ix.observe = ⟨bs, stop⟩ :=
  Proofs.Formats.Feather.V2.Dictionary.Traversal.observed w updates records values more bodies

end Silmaril.Formats.Feather.V2.Dictionary.Traversal
