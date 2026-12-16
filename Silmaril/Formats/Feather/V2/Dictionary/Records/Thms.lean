module

public import Silmaril.Formats.Feather.V2.Dictionary.Records.Defs
import Silmaril.Proofs.Formats.Feather.V2.Dictionary.Records.Replay
import Silmaril.Proofs.Formats.Feather.V2.Dictionary.Records.Indexed

/-! The [IPC file rules](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1544-L1569)
apply deltas in footer order. The singleton reader first checks global
framing, then all dictionary update headers and budgets, then all record
headers, before loading any dictionary values. A refusal publishes no index.

Record checks compare the [padded metadata extent](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1229-L1258)
and Message body declaration with the original Block. They charge declared
rows but do not apply the record body byte cap, validate column storage or
expand integer indices. Replay covers targeted failures of this profile. -/

public section

namespace Silmaril.Formats.Feather.V2.Dictionary.Records

open Arrow (FileBlock)
open Arrow.Dictionary (Field BatchMessage)
open Arrow.Dictionary.File
open Arrow.Dictionary.File.Internal (checkBlock checkRecords)
open Arrow.Dictionary.Stream (DictionaryValues)
open Delta.Internal (Budget readIndexed)
open Updates (Entry)

variable {lim : Arrow.Dictionary.File.Limits} {input : KBytes} {f : Field}
  {i rows next : Nat} {d : FileBlock} {ds : List FileBlock} {m : BatchMessage}
  {xs : List Entry} {r : Except OpenError (List Entry × Nat)}

/-- Exact original message or targeted envelope, extent or metadata error. -/
theorem block_eq {result : Except OpenError BatchMessage} (wf : input.wf = true)
    (w : BlockAt lim.ipc input i d result) :
    (checkBlock lim input (.record i) d).map (·.message) = result :=
  Proofs.Formats.Feather.V2.Dictionary.Records.block_eq wf w

/-- After both extents agree, only records within the remaining row allowance pass. -/
theorem charge_iff :
    charge f i rows d m = .ok next ↔
      m.kind = .record ∧ m.metadata.rowCount ≤ rows ∧ next = rows - m.metadata.rowCount :=
  Proofs.Formats.Feather.V2.Dictionary.Records.charge_iff

/-- Exact ordered descriptor/message list or first native refusal from any ordinal. -/
theorem records_eq (wf : input.wf = true) (w : Replay lim.ipc input f i rows ds r) :
    (checkRecords lim input f i rows ds).map (fun rs => rs.val.map entry) = r.map Prod.fst :=
  Proofs.Formats.Feather.V2.Dictionary.Records.records_eq wf w

/-- The failed prefix suffices even when subsequent record metadata is unavailable. -/
theorem refused {e : OpenError} (wf : input.wf = true) (w : Replay lim.ipc input f i rows ds (.error e)) :
    checkRecords lim input f i rows ds = .error e :=
  Proofs.Formats.Feather.V2.Dictionary.Records.refused wf w

/-- Recover the native proof-carrying record list from independent replay. -/
theorem accepted (wf : input.wf = true) (w : Replay lim.ipc input f i rows ds (.ok (xs, next))) :
    ∃ rs, checkRecords lim input f i rows ds = .ok rs ∧ rs.val.map entry = xs :=
  Proofs.Formats.Feather.V2.Dictionary.Records.accepted wf w

/-- Every original descriptor has a cut. Cumulative rows plus the remainder equal the initial allowance. -/
theorem charges {ipc : Arrow.Limits} (w : Replay ipc input f i rows ds (.ok (xs, next))) :
    xs.map Prod.fst = ds ∧ (cuts xs).sum + next = rows :=
  Proofs.Formats.Feather.V2.Dictionary.Records.charges w

/-- The descriptor and complete message determine the native record. -/
theorem entry_injective (u v : RecordBlock lim input) (same : entry u = entry v) :
    u = v :=
  Proofs.Formats.Feather.V2.Dictionary.Records.entry_injective u v same

/-- For witnessed matching records the exact cumulative row equation characterizes successful replay. -/
theorem ordered_iff {ipc : Arrow.Limits} (complete : ∀ e ∈ xs, RecordAt ipc input e) :
    Replay ipc input f i rows (xs.map Prod.fst) (.ok (xs, next)) ↔
      (cuts xs).sum + next = rows :=
  Proofs.Formats.Feather.V2.Dictionary.Records.ordered_iff complete

variable {limits : Delta.Limits} {foot : Arrow.Dictionary.DeltaFileFooter}
  {base : Entry} {adds headers : List Entry} {budget : Budget} {left : Nat}
  {values₀ : DictionaryValues} {vs : List DictionaryValues}

/-- Both native entry points return the same index, with the witnessed messages and
footer-ordered dictionary. Only dictionary updates need payload evidence. -/
theorem opened (w : Framing.FileAt limits input foot)
    (updates : Updates.Replay limits.file.ipc input foot.field false 0 (Updates.initial limits)
      (foot.base :: foot.deltas) (.ok (base :: adds, budget)))
    (records : Replay limits.file.ipc input foot.field 0 limits.file.totalRows foot.records
      (.ok (headers, left)))
    (values : Payload.ValuesAt limits.file.ipc input base values₀)
    (more : List.Forall₂ (Payload.ValuesAt limits.file.ipc input) adds vs) :
    ∃ ix, readIndexed limits input w.span w.trailer.wire = .ok ix ∧
      Delta.readIndex limits input = .ok ix ∧ ix.span = w.span ∧ ix.footer = foot ∧
      ix.schemaEnd = 16 + w.size ∧ Updates.entry ix.base = base ∧ ix.deltas.map Updates.entry = adds ∧
      ix.recordIndex.records.map entry = headers ∧ ix.dictionary.toList = values₀ ++ vs.flatten :=
  Proofs.Formats.Feather.V2.Dictionary.Records.opened w updates records values more

/-- Record refusal follows dictionary preflight and precedes base decoding.
No dictionary body or later record header is required. -/
theorem opening_error {e : Arrow.Dictionary.File.OpenError} (w : Framing.FileAt limits input foot)
    (updates : Updates.Replay limits.file.ipc input foot.field false 0 (Updates.initial limits)
      (foot.base :: foot.deltas) (.ok (base :: adds, budget)))
    (records : Replay limits.file.ipc input foot.field 0 limits.file.totalRows foot.records (.error e)) :
    readIndexed limits input w.span w.trailer.wire = .error (.file e) ∧
      Delta.readIndex limits input = .error (.file e) :=
  Proofs.Formats.Feather.V2.Dictionary.Records.opening_error w updates records

/-- Each header belongs to the original record vector, with exact metadata
bytes, declared body length and a complete window before terminal EOS. -/
theorem located (w : Framing.FileAt limits input foot)
    (records : Replay limits.file.ipc input foot.field 0 limits.file.totalRows foot.records
      (.ok (headers, left))) {d : Arrow.FileBlock} {m : Arrow.Dictionary.BatchMessage}
    (mem : (d, m) ∈ headers) :
    d ∈ foot.records ∧ d.endOffset + 8 ≤ w.span.start ∧ m.kind = .record ∧
      m.bodyLength = d.bodyLength ∧
      Arrow.Dictionary.Stream.MessageWire limits.file input d.offset (d.metadataLength - 8) m :=
  Proofs.Formats.Feather.V2.Dictionary.Records.located w records mem

end Silmaril.Formats.Feather.V2.Dictionary.Records
