module

public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Thms
import Silmaril.Formats.Arrow.Framing.Thms

@[expose] public section

namespace Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream

open Silmaril.Formats.Arrow (EnvelopeWire readEnvelope readEnvelope_iff)
open Silmaril.Formats.Arrow.RecursiveSchema (Schema SchemaKind)
open Silmaril.Formats.Arrow.RecursiveSchema.Batch (LayoutKind Limits)
open Silmaril.Formats.Arrow.RecursiveSchema.Stream

variable {K O E : Type} [LayoutKind K] {observer : Observer K O E}

theorem poll_wire (sound : observer.Sound) {limits : Limits} {schema : Schema K}
    {input : KBytes} (wf : input.wf = true) (remaining ordinal offset : Nat) :
    StepWireWith observer limits schema input ordinal offset
      (pollWith observer limits schema input wf ordinal offset remaining) := by
  unfold pollWith
  split
  · rename_i cause envelope
    exact ⟨rfl, rfl, .envelope envelope⟩
  · rename_i envelope
    have original := (readEnvelope_iff _ _ _ _ wf).mp envelope
    split
    · rename_i exactEnd
      exact ⟨rfl, rfl, original, exactEnd⟩
    · rename_i trailing
      exact ⟨rfl, rfl, .trailingBytes original trailing⟩
  · rename_i size envelope
    have original := (readEnvelope_iff _ _ _ _ wf).mp envelope
    cases remaining with
    | zero => exact ⟨rfl, rfl, .batchLimit original⟩
    | succ fuel =>
      unfold pollRecordWith
      have same := Formats.Arrow.RecursiveSchema.Batch.readFrame_of_envelope (schema := schema) wf envelope
      split
      · rename_i cause batchRead
        exact ⟨rfl, rfl, .batch original (same.trans batchRead)⟩
      · rename_i frame batchRead
        split
        · rename_i cause rowRead
          exact ⟨rfl, rfl, .rows (same.trans batchRead) rowRead⟩
        · rename_i observed rowRead
          exact ⟨frame, observed, same.trans batchRead, rowRead,
            sound rowRead, rfl⟩

private theorem drain_wire (sound : observer.Sound) {limits : Limits} {schema : Schema K}
    {input : KBytes} (wf : input.wf = true) (remaining ordinal offset : Nat)
    (completed : List (Completed O)) :
    ∃ batches,
      (drainWith observer limits schema input wf remaining ordinal offset completed).1 = completed.reverse ++ batches ∧
      CursorChainWith observer limits schema input remaining ordinal offset batches
        (drainWith observer limits schema input wf remaining ordinal offset completed).2 := by
  induction remaining generalizing ordinal offset completed with
  | zero =>
    have wire := poll_wire sound (limits := limits) (schema := schema) wf 0 ordinal offset
    cases reply : pollWith observer limits schema input wf ordinal offset 0 with
    | stop terminal =>
      rw [reply] at wire
      exact ⟨[], by simp [drainWith, reply], by simpa [drainWith, reply] using CursorChainWith.stop wire⟩
  | succ remaining ih =>
    have wire := poll_wire sound (limits := limits) (schema := schema) wf (remaining + 1) ordinal offset
    cases reply : pollWith observer limits schema input wf ordinal offset (remaining + 1) with
    | stop terminal =>
      rw [reply] at wire
      exact ⟨[], by simp [drainWith, reply], by simpa [drainWith, reply] using CursorChainWith.stop wire⟩
    | yield record =>
      rw [reply] at wire
      obtain ⟨batches, order, rest⟩ := ih (ordinal + 1) record.next (record :: completed)
      refine ⟨record :: batches, ?_, ?_⟩
      · simpa [drainWith, reply, List.reverse_cons, List.append_assoc] using order
      · simpa [drainWith, reply] using CursorChainWith.more wire rest

theorem readTraceWith_wire [SchemaKind K] (sound : observer.Sound) {limits : Limits}
    {input : KBytes} {trace : Trace K O E}
    (accepted : readTraceWith observer limits input = .ok trace) : TraceWireWith observer limits input trace := by
  unfold readTraceWith at accepted
  split at accepted
  · contradiction
  · rename_i schema offset opened
    have wf := Formats.Arrow.RecursiveSchema.readFrameFor_source opened
    have wire := Formats.Arrow.RecursiveSchema.readFrameFor_wire opened
    obtain ⟨batches, order, chain⟩ := drain_wire sound wf limits.schema.ipc.batches 0 offset []
      (limits := limits) (schema := schema)
    cases result : drainWith observer limits schema input wf limits.schema.ipc.batches 0 offset [] with
    | mk records terminal =>
      simp [result] at accepted order chain
      subst trace
      subst records
      exact ⟨wf, wire, chain⟩

theorem record_coordinates {limits : Limits}
    {schema : Schema K} {input : KBytes} {ordinal offset : Nat} {record : Completed O}
    (wire : RecordWireWith observer limits schema input ordinal offset record) :
    record.ordinal = ordinal ∧ record.offset = offset ∧ offset < record.next ∧ record.next ≤ input.len := by
  obtain ⟨frame, _, _, _, _, rfl⟩ := wire
  have bound := frame.wire.body_bound.2
  exact ⟨rfl, rfl, by simp [Completed.ofFrame, Completed.next]; omega, bound⟩

theorem chain_end {limits : Limits} {schema : Schema K}
    {input : KBytes} {remaining ordinal offset : Nat} {batches : List (Completed O)} {terminal : End E}
    (chain : CursorChainWith observer limits schema input remaining ordinal offset batches terminal) :
    ∃ unspent finalOffset, unspent + batches.length = remaining ∧
      EndWireWith observer limits schema input unspent (ordinal + batches.length) finalOffset terminal := by
  induction chain with
  | @stop remaining ordinal offset terminal endWire =>
    exact ⟨remaining, offset, by simp, by simpa using endWire⟩
  | more original rest ih =>
    obtain ⟨unspent, finalOffset, spent, endWire⟩ := ih
    exact ⟨unspent, finalOffset, by simp only [List.length_cons]; omega,
      by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using endWire⟩

theorem chain_offset {limits : Limits}
    {schema : Schema K} {input : KBytes} {remaining ordinal offset : Nat} {batches : List (Completed O)}
    {terminal : End E} (chain : CursorChainWith observer limits schema input remaining ordinal offset batches terminal) :
    terminal.offset = batches.foldl (fun _ batch => batch.next) offset := by
  induction chain with
  | @stop _ _ _ terminal endWire => cases terminal <;> exact endWire.2.1
  | more _ _ ih => exact ih

theorem record_of_mem {limits : Limits} {schema : Schema K}
    {input : KBytes} {remaining ordinal offset : Nat} {batches : List (Completed O)}
    {terminal : End E} (chain : CursorChainWith observer limits schema input remaining ordinal offset batches terminal)
    {record : Completed O} (member : record ∈ batches) :
    RecordWireWith observer limits schema input record.ordinal record.offset record := by
  induction chain with
  | stop terminal => simp at member
  | more original rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨ordinal, offset, _, _⟩ := record_coordinates original
      simpa only [ordinal, offset] using original
    · exact ih later

theorem readTraceWith_eos [SchemaKind K] (sound : observer.Sound) {limits : Limits}
    {input : KBytes} {trace : Trace K O E} {ordinal offset : Nat}
    (accepted : readTraceWith observer limits input = .ok trace) (eos : trace.terminal = .eos ordinal offset) :
    ordinal = trace.batches.length ∧ EnvelopeWire limits.schema.ipc input.toList offset .eos ∧
      offset + 8 = input.len := by
  obtain ⟨_, _, _, terminal⟩ := chain_end (readTraceWith_wire sound accepted).chain
  rw [eos] at terminal
  obtain ⟨count, cursor, original, exactEnd⟩ := terminal
  subst offset
  exact ⟨by simpa using count, original, exactEnd⟩

theorem readTraceWith_failure [SchemaKind K] (sound : observer.Sound) {limits : Limits}
    {input : KBytes} {trace : Trace K O E} {ordinal offset : Nat} {cause : Cause E}
    (accepted : readTraceWith observer limits input = .ok trace)
    (failed : trace.terminal = .failed ordinal offset cause) :
    ordinal = trace.batches.length ∧ ∃ unspent, unspent + ordinal = limits.schema.ipc.batches ∧
      FailureWireWith observer limits trace.schema input offset unspent cause := by
  obtain ⟨unspent, _, budget, terminal⟩ := chain_end (readTraceWith_wire sound accepted).chain
  rw [failed] at terminal
  obtain ⟨count, cursor, original⟩ := terminal
  subst offset
  exact ⟨by simpa using count, unspent, by omega, original⟩

theorem readWith_iff [SchemaKind K] {limits : Limits}
    {input : KBytes} {trace : Trace K O E} :
    readWith observer limits input = .ok trace ↔
      readTraceWith observer limits input = .ok trace ∧ ∃ ordinal offset, trace.terminal = .eos ordinal offset := by
  unfold Formats.Arrow.RecursiveSchema.Stream.readWith
  simp only [bind, Except.bind]
  cases opened : readTraceWith observer limits input with
  | error cause => simp [Except.mapError]
  | ok observed =>
    cases ended : observed.terminal with
    | eos ordinal offset =>
      simp [Except.mapError, ended, pure, Except.pure]
      exact fun same => same ▸ ⟨ordinal, offset, ended⟩
    | failed ordinal offset cause =>
      simp [Except.mapError, ended]
      rintro rfl index cursor impossible
      rw [ended] at impossible
      contradiction

public theorem record_at {limits : Limits} {input : KBytes}
    {schema : Schema K} {remaining ordinal offset : Nat}
    {batches : List (Completed O)} {terminal : End E}
    (chain : CursorChainWith observer limits schema input remaining ordinal offset batches terminal)
    {index : Nat} {batch : Completed O} (found : batches[index]? = some batch) :
    RecordWireWith observer limits schema input (ordinal + index) batch.offset batch := by
  induction chain generalizing index with
  | stop => simp at found
  | more original _ ih =>
    cases index with
    | zero =>
      simp at found
      subst batch
      simpa only [Nat.add_zero, (record_coordinates original).2.1] using original
    | succ index =>
      have later := ih (by simpa only [List.getElem?_cons_succ] using found)
      simpa only [Nat.add_assoc, Nat.add_comm 1 index] using later

end Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream
