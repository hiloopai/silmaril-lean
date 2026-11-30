module

public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Defs
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream.Wire
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Thms

@[expose] public section

namespace Silmaril.Formats.Arrow.RecursiveSchema.Stream

theorem rowObserver_sound (K : Type) [IpcKind K] : (rowObserver K).Sound :=
  fun read => Batch.Rows.decode_wire read

theorem readTraceWith_wire {K O E : Type} [Batch.LayoutKind K] [SchemaKind K]
    {observer : Observer K O E} (sound : observer.Sound)
    {limits : Batch.Limits} {input : KBytes} {trace : Trace K O E}
    (accepted : readTraceWith observer limits input = .ok trace) : TraceWireWith observer limits input trace :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.readTraceWith_wire sound accepted

theorem CursorChainWith.end_wire {K O E : Type} [Batch.LayoutKind K] {observer : Observer K O E}
    {limits : Batch.Limits} {schema : Schema K} {input : KBytes} {remaining ordinal offset : Nat}
    {batches : List (Completed O)} {terminal : End E}
    (chain : CursorChainWith observer limits schema input remaining ordinal offset batches terminal) :
    ∃ unspent finalOffset, unspent + batches.length = remaining ∧
      EndWireWith observer limits schema input unspent (ordinal + batches.length) finalOffset terminal :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.chain_end chain

theorem CursorChainWith.record_at {K O E : Type} [Batch.LayoutKind K] {observer : Observer K O E}
    {limits : Batch.Limits} {schema : Schema K} {input : KBytes} {remaining ordinal offset : Nat}
    {batches : List (Completed O)} {terminal : End E}
    (chain : CursorChainWith observer limits schema input remaining ordinal offset batches terminal)
    {index : Nat} {batch : Completed O} (found : batches[index]? = some batch) :
    RecordWireWith observer limits schema input (ordinal + index) batch.offset batch :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.record_at chain found

theorem CursorChainWith.record_of_mem {K O E : Type} [Batch.LayoutKind K] {observer : Observer K O E}
    {limits : Batch.Limits} {schema : Schema K} {input : KBytes} {remaining ordinal offset : Nat}
    {batches : List (Completed O)} {terminal : End E}
    (chain : CursorChainWith observer limits schema input remaining ordinal offset batches terminal)
    {record : Completed O} (member : record ∈ batches) :
    RecordWireWith observer limits schema input record.ordinal record.offset record :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.record_of_mem chain member

theorem CursorChainWith.end_offset {K O E : Type} [Batch.LayoutKind K] {observer : Observer K O E}
    {limits : Batch.Limits} {schema : Schema K} {input : KBytes} {remaining ordinal offset : Nat}
    {batches : List (Completed O)} {terminal : End E}
    (chain : CursorChainWith observer limits schema input remaining ordinal offset batches terminal) :
    terminal.offset = batches.foldl (fun _ batch => batch.next) offset :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.chain_offset chain

theorem readTraceWith_eos {K O E : Type} [Batch.LayoutKind K] [SchemaKind K] {observer : Observer K O E}
    (sound : observer.Sound) {limits : Batch.Limits} {input : KBytes} {trace : Trace K O E}
    {ordinal offset : Nat} (accepted : readTraceWith observer limits input = .ok trace)
    (eos : trace.terminal = .eos ordinal offset) :
    ordinal = trace.batches.length ∧ EnvelopeWire limits.schema.ipc input.toList offset .eos ∧
      offset + 8 = input.len :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.readTraceWith_eos sound accepted eos

theorem readTraceWith_failure {K O E : Type} [Batch.LayoutKind K] [SchemaKind K] {observer : Observer K O E}
    (sound : observer.Sound) {limits : Batch.Limits} {input : KBytes} {trace : Trace K O E}
    {ordinal offset : Nat} {cause : Cause E} (accepted : readTraceWith observer limits input = .ok trace)
    (failed : trace.terminal = .failed ordinal offset cause) :
    ordinal = trace.batches.length ∧ ∃ unspent, unspent + ordinal = limits.schema.ipc.batches ∧
      FailureWireWith observer limits trace.schema input offset unspent cause :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.readTraceWith_failure sound accepted failed

theorem readWith_iff {K O E : Type} [Batch.LayoutKind K] [SchemaKind K] {observer : Observer K O E}
    {limits : Batch.Limits} {input : KBytes} {trace : Trace K O E} :
    readWith observer limits input = .ok trace ↔
      readTraceWith observer limits input = .ok trace ∧ ∃ ordinal offset, trace.terminal = .eos ordinal offset :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.readWith_iff

/-- Every successful step binds its original frame. A terminal step binds
the exact reached envelope, limit, layout or row outcome. -/
theorem poll_wire {K : Type} [IpcKind K] {limits : Batch.Limits} {schema : Schema K} {input : KBytes}
    (wf : input.wf = true) (remaining ordinal offset : Nat) :
    StepWire limits schema input ordinal offset
      (poll limits schema input wf ordinal offset remaining) :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.poll_wire (rowObserver_sound K) wf remaining ordinal offset

/-- Open the original schema and certify the exact cursor chain through the
complete prefix, including when the next frame fails. -/
theorem readTraceFor_wire {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes} {trace : Trace K}
    (accepted : readTraceFor K limits input = .ok trace) : TraceWire limits input trace :=
  readTraceWith_wire (rowObserver_sound K) accepted

theorem readTrace_wire {limits : Batch.Limits} {input : KBytes} {trace : Trace}
    (accepted : readTrace limits input = .ok trace) : TraceWire limits input trace :=
  readTraceFor_wire accepted

/-- A completed batch advances strictly from its original offset and
ends inside the original carrier. -/
theorem RecordWire.coordinates {K : Type} [IpcKind K] {limits : Batch.Limits} {schema : Schema K} {input : KBytes}
    {ordinal offset : Nat} {record : Completed}
    (wire : RecordWire limits schema input ordinal offset record) :
    record.ordinal = ordinal ∧ record.offset = offset ∧ offset < record.next ∧ record.next ≤ input.len :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.record_coordinates wire

theorem readTraceFor_open_error {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes}
    {error : RecursiveSchema.Error} (original : RecursiveSchema.readFrameFor K limits.schema input = .error error) :
    readTraceFor K limits input = .error error := by
  unfold readTraceFor readTraceWith
  split <;> simp_all

theorem readTrace_open_error {limits : Batch.Limits} {input : KBytes} {error : RecursiveSchema.Error}
    (original : RecursiveSchema.readFrame limits.schema input = .error error) :
    readTrace limits input = .error error :=
  readTraceFor_open_error original

theorem CursorChain.end_wire {K : Type} [IpcKind K] {limits : Batch.Limits} {schema : Schema K} {input : KBytes}
    {remaining ordinal offset : Nat} {batches : List Completed} {terminal : End}
    (chain : CursorChain limits schema input remaining ordinal offset batches terminal) :
    ∃ unspent finalOffset, unspent + batches.length = remaining ∧
      EndWire limits schema input unspent (ordinal + batches.length) finalOffset terminal :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.chain_end chain

/-- The reached failure or EOS is at the exact end of the completed prefix.
For an empty prefix this is the original schema end. -/
theorem CursorChain.end_offset {K : Type} [IpcKind K] {limits : Batch.Limits} {schema : Schema K}
    {input : KBytes} {remaining ordinal offset : Nat} {batches : List Completed} {terminal : End}
    (chain : CursorChain limits schema input remaining ordinal offset batches terminal) :
    terminal.offset = batches.foldl (fun _ batch => batch.next) offset :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.chain_offset chain

/-- Each retained record has its original frame at its reported coordinates. -/
theorem CursorChain.record_of_mem {K : Type} [IpcKind K] {limits : Batch.Limits} {schema : Schema K} {input : KBytes}
    {remaining ordinal offset : Nat} {batches : List Completed} {terminal : End}
    (chain : CursorChain limits schema input remaining ordinal offset batches terminal)
    {record : Completed} (member : record ∈ batches) :
    RecordWire limits schema input record.ordinal record.offset record :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.record_of_mem chain member

/-- Retrieve a completed original frame by its position in the checked chain. -/
theorem CursorChain.record_at {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes}
    {schema : Schema K} {remaining ordinal offset : Nat} {batches : List Completed} {terminal : End}
    (chain : CursorChain limits schema input remaining ordinal offset batches terminal)
    {index : Nat} {batch : Completed} (found : batches[index]? = some batch) :
    RecordWire limits schema input (ordinal + index) batch.offset batch :=
  Proofs.Formats.Arrow.RecursiveSchema.Stream.record_at chain found

theorem RecordWire.rows {K : Type} [IpcKind K] {limits : Batch.Limits} {schema : Schema K} {input : KBytes}
    {ordinal offset : Nat} {record : Completed} (wire : RecordWire limits schema input ordinal offset record) :
    record.observed.rows.length = record.observed.rowCount ∧
      ∀ row ∈ record.observed.rows, Batch.Rows.RowFits schema.fields row := by
  obtain ⟨_, _, _, _, logical, rfl⟩ := wire
  exact ⟨logical.count.trans logical.rowCount.symm, logical.typed⟩

theorem readTraceFor_eos {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes} {trace : Trace K} {ordinal offset : Nat}
    (accepted : readTraceFor K limits input = .ok trace) (eos : trace.terminal = .eos ordinal offset) :
    ordinal = trace.batches.length ∧ EnvelopeWire limits.schema.ipc input.toList offset .eos ∧
      offset + 8 = input.len :=
  readTraceWith_eos (rowObserver_sound K) accepted eos

theorem readTrace_eos {limits : Batch.Limits} {input : KBytes} {trace : Trace} {ordinal offset : Nat}
    (accepted : readTrace limits input = .ok trace) (eos : trace.terminal = .eos ordinal offset) :
    ordinal = trace.batches.length ∧ EnvelopeWire limits.schema.ipc input.toList offset .eos ∧
      offset + 8 = input.len :=
  readTraceFor_eos accepted eos

theorem readTraceFor_failure {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes} {trace : Trace K}
    {ordinal offset : Nat} {cause : Cause} (accepted : readTraceFor K limits input = .ok trace)
    (failed : trace.terminal = .failed ordinal offset cause) :
    ordinal = trace.batches.length ∧ ∃ unspent, unspent + ordinal = limits.schema.ipc.batches ∧
      FailureWire limits trace.schema input offset unspent cause :=
  readTraceWith_failure (rowObserver_sound K) accepted failed

theorem readTrace_failure {limits : Batch.Limits} {input : KBytes} {trace : Trace}
    {ordinal offset : Nat} {cause : Cause} (accepted : readTrace limits input = .ok trace)
    (failed : trace.terminal = .failed ordinal offset cause) :
    ordinal = trace.batches.length ∧ ∃ unspent, unspent + ordinal = limits.schema.ipc.batches ∧
      FailureWire limits trace.schema input offset unspent cause :=
  readTraceFor_failure accepted failed

/-- Strict success is precisely admission with a successful terminal trace. -/
theorem readFor_iff {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes} {trace : Trace K} :
    readFor K limits input = .ok trace ↔
      readTraceFor K limits input = .ok trace ∧ ∃ ordinal offset, trace.terminal = .eos ordinal offset :=
  readWith_iff

theorem read_iff {limits : Batch.Limits} {input : KBytes} {trace : Trace} :
    read limits input = .ok trace ↔
      readTrace limits input = .ok trace ∧ ∃ ordinal offset, trace.terminal = .eos ordinal offset :=
  readFor_iff

theorem readFor_eos {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes}
    {trace : Trace K} (accepted : readFor K limits input = .ok trace) :
    ∃ offset, trace.terminal = .eos trace.batches.length offset ∧
      EnvelopeWire limits.schema.ipc input.toList offset .eos ∧ offset + 8 = input.len := by
  obtain ⟨opened, ordinal, offset, ending⟩ := readFor_iff.mp accepted
  obtain ⟨rfl, original, exactEnd⟩ := readTraceFor_eos opened ending
  exact ⟨offset, ending, original, exactEnd⟩

end Silmaril.Formats.Arrow.RecursiveSchema.Stream
