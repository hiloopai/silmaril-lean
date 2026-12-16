module

public import Silmaril.Formats.Feather.V2.Dictionary.Framing.Defs
public import Silmaril.Formats.Feather.V2.Dictionary.Payload.Defs

/-! Original record headers in a bounded singleton V5 dictionary file.
The record allowance counts declared rows independently of the number of
entries in the dictionary. An empty record still consumes an ordinal. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Dictionary.Records

open Arrow (FileBlock EnvelopeWire)
open Arrow.Dictionary (Field BatchMessage)
open Arrow.Dictionary.File (OpenError RecordBlock)
open Updates (Entry HeaderAt)

/-- The signed length guard and per-message cap precede even the vector
references in [RecordBatch](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L86-L120). -/
structure RowWord (ipc : Arrow.Limits) (s : KBytes) (rows : Nat) where
  length : Nat
  message : Temporal.Metadata.MessageAt ipc s 3 length
  shape : message.payload.slots ≤ 5
  word : V1.FlatBuffers.ScalarField s message.payload 0 8 rows

/-- Targeted replay of the original prefix and header. An extent failure
needs only the envelope. A parsed body length can disagree even in its
alignment with the aligned footer declaration. -/
inductive BlockAt (ipc : Arrow.Limits) (input : KBytes) (i : Nat) (d : FileBlock) :
    Except OpenError BatchMessage → Prop where
  | marker : d.offset % 8 = 0 → d.offset + 8 ≤ input.len → input.read d.offset 4 = 0 →
      BlockAt ipc input i d (.error (.block (.record i) d.offset (.envelope (.malformed .continuation))))
  | eos : EnvelopeWire ipc input.toList d.offset .eos →
      BlockAt ipc input i d (.error (.descriptor (.record i) d.offset (.malformed .schemaOrder)))
  | extent {size} : EnvelopeWire ipc input.toList d.offset (.metadata size) →
      8 + size ≠ d.metadataLength →
      BlockAt ipc input i d (.error (.descriptor (.record i) d.offset (.malformed .metadataLength)))
  | rows {size n} : EnvelopeWire ipc input.toList d.offset (.metadata size) →
      8 + size = d.metadataLength → RowWord ipc (input.slice (d.offset + 8) size) n →
      (2^63 ≤ n ∨ ipc.rows < n) →
      BlockAt ipc input i d (.error (.block (.record i) d.offset
        (.metadata (if 2^63 ≤ n then .malformed .flatbuffer else .limit .rows))))
  | header {size m} : EnvelopeWire ipc input.toList d.offset (.metadata size) →
      8 + size = d.metadataLength → HeaderAt ipc (input.slice (d.offset + 8) size) m →
      BlockAt ipc input i d
        (if m.bodyLength = d.bodyLength then .ok m
         else .error (.descriptor (.record i) d.offset (.malformed .bodyLength)))

/-- Positive case, independent of the ordinal and cumulative allowance. -/
def RecordAt (ipc : Arrow.Limits) (input : KBytes) (e : Entry) : Prop :=
  ∃ size, EnvelopeWire ipc input.toList e.1.offset (.metadata size) ∧
    8 + size = e.1.metadataLength ∧ HeaderAt ipc (input.slice (e.1.offset + 8) size) e.2 ∧
    e.2.bodyLength = e.1.bodyLength ∧ e.2.kind = .record

/-- Only a matching body declaration reaches the role and row checks. -/
def charge (f : Field) (i rows : Nat) (d : FileBlock) (m : BatchMessage) : Except OpenError Nat :=
  match m.kind with
  | .dictionary id delta =>
    .error (.block (.record i) d.offset
      (if id ≠ f.id then .wrongId f.id id else if delta then .delta else .replacement))
  | .record =>
    if m.metadata.rowCount ≤ rows then .ok (rows - m.metadata.rowCount)
    else .error (.block (.record i) d.offset .rowLimit)

/-- Visit descriptors in the supplied order. Either refusal ends the
evidence at this ordinal, without any condition on the suffix. -/
inductive Replay (ipc : Arrow.Limits) (input : KBytes) (f : Field) :
    Nat → Nat → List FileBlock → Except OpenError (List Entry × Nat) → Prop where
  | done {i rows} : Replay ipc input f i rows [] (.ok ([], rows))
  | block {i rows d ds e} : BlockAt ipc input i d (.error e) →
      Replay ipc input f i rows (d :: ds) (.error e)
  | refused {i rows d ds m e} : BlockAt ipc input i d (.ok m) → charge f i rows d m = .error e →
      Replay ipc input f i rows (d :: ds) (.error e)
  | more {i rows d ds m next r} : BlockAt ipc input i d (.ok m) → charge f i rows d m = .ok next →
      Replay ipc input f (i + 1) next ds r →
      Replay ipc input f i rows (d :: ds) (r.map fun (xs, left) => ((d, m) :: xs, left))

/-- The computational fields of a checked record. -/
def entry {lim : Arrow.Dictionary.File.Limits} {input : KBytes} (r : RecordBlock lim input) : Entry :=
  (r.descriptor, r.block.message)

def cuts (xs : List Entry) : List Nat := xs.map (·.2.metadata.rowCount)

end Silmaril.Formats.Feather.V2.Dictionary.Records
