module

public import Silmaril.Formats.Feather.V2.Dictionary.Expansion.Defs
import Silmaril.Proofs.Formats.Feather.V2.Dictionary.Expansion.Column
import Silmaril.Proofs.Formats.Feather.V2.Dictionary.Expansion.Selected

/-! Selected record readback for the singleton dictionary file reader.
[IPC file semantics](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1557-L1569)
apply deltas in footer order. All headers and dictionary bodies are checked
at opening. Only the selected record then needs column and lookup evidence.
Native byte and row guards precede expansion. They do not bound the sum
of expanded string lengths. Errors below are targeted refusals. -/

public section

namespace Silmaril.Formats.Feather.V2.Dictionary.Expansion

open Arrow (Buffer FieldNode Value)
open Arrow.Dictionary (Field BatchMessage)
open Arrow.Dictionary.File
open Arrow.Dictionary.Stream (Batch DictionaryValues Error Indices int32?)
open Arrow.Dictionary.Stream.Internal (expandFrom readRecord readColumn indexField)
open Updates (Entry)

variable {bitmap data : KBytes} {i : Nat} {xs : Indices}
  {lim : Limits} {input : KBytes} {start rows : Nat} {f : Field} {m : BatchMessage}
  {dict : DictionaryValues} {e : Error}

/-- A masked slot still requires four bytes. No sign or range check belongs to the column. -/
theorem slot_iff (bits : bitmap.wf = true) (words : data.wf = true) (x : Option Int32) :
    Arrow.Body.CellWire (.int32 bitmap data) i (x.map Value.int32) ↔ Slot bitmap data i x :=
  Proofs.Formats.Feather.V2.Dictionary.Expansion.slot_iff bits words x

/-- The node null count measures absent indices, independently of dictionary contents. -/
theorem column_iff (bits : bitmap.wf = true) (words : data.wf = true) (node : FieldNode) :
    Arrow.Body.readColumn node (.int32 bitmap data) = .ok (tagged xs) ↔
      Cells node bitmap data xs ∧ xs.countP Option.isNone = node.nullCount :=
  Proofs.Formats.Feather.V2.Dictionary.Expansion.column_iff bits words node

/-- Either descriptor selects its exact extent in the original carrier. -/
theorem window_exact (wf : input.wf = true) (extent : start + m.bodyLength ≤ input.len)
    (l : Layout f m) {b : Buffer} (h : b ∈ m.metadata.buffers) :
    (window input start m b).wf = true ∧ (window input start m b).len = b.length ∧
      (window input start m b).toList = (input.toList.drop (start + b.offset)).take b.length :=
  Proofs.Formats.Feather.V2.Dictionary.Expansion.window_exact wf extent l h

/-- The LE32 word at the absolute file position exists even when the index is null. -/
theorem word_exact (wf : input.wf = true) (extent : start + m.bodyLength ≤ input.len)
    (l : Layout f m) (cells : Cells l.node (window input start m l.bitmap) (window input start m l.data) xs)
    (j : Fin xs.length) :
    let word := KBytes.leVal ((input.toList.drop (start + l.data.offset + 4 * j.val)).take 4)
    (window input start m l.data).readLE (4 * j.val) 4 = some word ∧
      ∃ live, Payload.Bit (window input start m l.bitmap) j.val live ∧
        xs[j.val] = if live then some (Int32.ofNat word) else none :=
  Proofs.Formats.Feather.V2.Dictionary.Expansion.word_exact wf extent l cells j

/-- The native column projection respects the body cap, layout, bitmap, storage and null count. -/
theorem column_eq {r : Except Error Indices} (wf : input.wf = true)
    (aligned : start % 8 = 0) (padded : m.bodyLength % 8 = 0) (extent : start + m.bodyLength ≤ input.len)
    (h : ColumnAt lim.ipc input start f m r) :
    (readColumn lim input start m (indexField f)).map (List.map int32?) = r :=
  Proofs.Formats.Feather.V2.Dictionary.Expansion.column_eq wf aligned padded extent h

/-- The first invalid live lookup determines the error even with an unconstrained lookup suffix. -/
theorem first_error (bad : FirstBad dict i xs e) :
    expandFrom dict.toArray xs i = .error e :=
  Proofs.Formats.Feather.V2.Dictionary.Expansion.first_error bad

/-- A standalone record with too few remaining rows is refused before any body checks. -/
theorem row_limit (short : rows < m.metadata.rowCount) :
    readRecord lim input start f dict.toArray rows m = .error .rowLimit := by
  simp [readRecord, short]

/-- Lookup starts at batch-local row zero after the full column has passed. -/
theorem batch_eq {r : Except Error Batch} (wf : input.wf = true)
    (aligned : start % 8 = 0) (padded : m.bodyLength % 8 = 0) (extent : start + m.bodyLength ≤ input.len)
    (allow : m.metadata.rowCount ≤ rows) (h : BatchAt lim.ipc input start f m dict r) :
    readRecord lim input start f dict.toArray rows m = r :=
  Proofs.Formats.Feather.V2.Dictionary.Expansion.batch_eq wf aligned padded extent allow h

variable {limits : Delta.Limits} {foot : Arrow.Dictionary.DeltaFileFooter}
  {base : Entry} {adds headers : List Entry} {budget : Delta.Internal.Budget} {left : Nat}
  {values₀ : DictionaryValues} {vs : List DictionaryValues}

/-- One exact opening works for every independently witnessed selection.
Every batch uses the final dictionary, including records physically before a delta.
An absent ordinal needs no body. A zero-row batch is present and must pass layout. -/
theorem selected (w : Framing.FileAt limits input foot)
    (updates : Updates.Replay limits.file.ipc input foot.field false 0 (Updates.initial limits)
      (foot.base :: foot.deltas) (.ok (base :: adds, budget)))
    (records : Records.Replay limits.file.ipc input foot.field 0 limits.file.totalRows foot.records
      (.ok (headers, left)))
    (values : Payload.ValuesAt limits.file.ipc input base values₀)
    (more : List.Forall₂ (Payload.ValuesAt limits.file.ipc input) adds vs) :
    ∃ ix, Delta.readIndex limits input = .ok ix ∧ ix.footer = foot ∧
      ix.recordIndex.records.map Records.entry = headers ∧ ix.dictionary.toList = values₀ ++ vs.flatten ∧
      ∀ n r, SelectionAt limits.file.ipc input foot.field (values₀ ++ vs.flatten) headers[n]? r →
        ix.readBatchAt n = r :=
  Proofs.Formats.Feather.V2.Dictionary.Expansion.selected w updates records values more

end Silmaril.Formats.Feather.V2.Dictionary.Expansion
