module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Replacement.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Thms
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events.Projection
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events.Alignment
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Replacement.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Thms

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events

variable {Cause : Type}

/-- Opening errors remain outside the stream trace. -/
theorem ofRead_opening {Trace : Type} (fields : Trace → List MixedValueField)
    (batches : Trace → List Values.Batch) (stop : Trace → Option (Nat × Nat × Cause))
    (error : Many.OpenError) :
    (ofRead fields batches stop (.error error)).collect = .error (.opening error) :=
  rfl

/-- Collect the ordered rows of every completed record and carry through EOS
or the exact physical read failure. -/
theorem ofRead_collect {Trace : Type} (fields : Trace → List MixedValueField)
    (batches : Trace → List Values.Batch) (stop : Trace → Option (Nat × Nat × Cause))
    (trace : Trace) (aligned : ∀ batch ∈ batches trace, Aligned (fields trace) batch) :
    ((ofRead fields batches stop (.ok trace)).collect.map fun observed =>
      (observed.table.schema, tableRows observed.table, observed.termination)) =
      .ok (schema (fields trace), (batches trace).flatMap expandedRows, termination (stop trace)) :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events.gather fields batches stop trace aligned

theorem strict_aligned {limits : Values.Limits} {input : KBytes} {trace : Values.Trace}
    (readback : Values.read limits input = .ok trace) {batch : Values.Batch}
    (member : batch ∈ trace.batches) : Aligned trace.fields batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events.strict_aligned (Values.read_wire readback) member

theorem append_aligned {limits : Values.Delta.Limits} {input : KBytes} {trace : Values.Delta.Trace}
    (readback : Values.Delta.read limits input = .ok trace) {batch : Values.Batch}
    (member : batch ∈ trace.events.filterMap appendRecord) : Aligned trace.fields batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events.append_aligned
    (Values.Delta.read_wire readback) member

theorem replacement_aligned {limits : Values.Replacement.Limits} {input : KBytes}
    {trace : Values.Replacement.Trace} (readback : Values.Replacement.read limits input = .ok trace)
    {batch : Values.Batch} (member : batch ∈ trace.events.filterMap replacementRecord) :
    Aligned trace.fields batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events.replacement_aligned
    (Values.Replacement.read_wire readback) member

namespace Lz4

open Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events

theorem strict_aligned {limits : Values.Lz4.Limits} {input : KBytes} {trace : Values.Lz4.Trace}
    (readback : Values.Lz4.read limits input = .ok trace) {batch : Values.Batch}
    (member : batch ∈ trace.batches) : Aligned trace.fields batch := by
  obtain ⟨_, _, _, original, rfl⟩ := (Values.Lz4.read_wire readback).batch_uses_schema member
  exact compressed_record_aligned (lz4_checks_layout limits) original

theorem append_aligned {limits : Values.Lz4.Delta.Limits} {input : KBytes} {trace : Values.Lz4.Delta.Trace}
    (readback : Values.Lz4.Delta.read limits input = .ok trace) {batch : Values.Batch}
    (member : batch ∈ trace.events.filterMap appendRecord) : Aligned trace.fields batch :=
  compressed_append_aligned (lz4_checks_layout limits.lz4) (Values.Lz4.Delta.read_wire readback) member

theorem replacement_aligned {limits : Values.Lz4.Replacement.Limits} {input : KBytes}
    {trace : Values.Lz4.Replacement.Trace} (readback : Values.Lz4.Replacement.read limits input = .ok trace)
    {batch : Values.Batch} (member : batch ∈ trace.events.filterMap replacementRecord) :
    Aligned trace.fields batch :=
  compressed_replacement_aligned (lz4_checks_layout limits.lz4)
    (Values.Lz4.Replacement.read_wire readback) member

end Lz4

namespace Zstd

open Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events

theorem strict_aligned {limits : Values.Zstd.Limits} {input : KBytes} {trace : Values.Zstd.Trace}
    (readback : Values.Zstd.read limits input = .ok trace) {batch : Values.Batch}
    (member : batch ∈ trace.batches) : Aligned trace.fields batch := by
  obtain ⟨_, _, _, original, rfl⟩ := Values.Zstd.TraceWire.batch_uses_schema (Values.Zstd.read_wire readback) member
  exact compressed_record_aligned (zstd_checks_layout limits) original

theorem append_aligned {limits : Values.Zstd.Delta.Limits} {input : KBytes} {trace : Values.Zstd.Delta.Trace}
    (readback : Values.Zstd.Delta.read limits input = .ok trace) {batch : Values.Batch}
    (member : batch ∈ trace.events.filterMap appendRecord) : Aligned trace.fields batch :=
  compressed_append_aligned (zstd_checks_layout limits.zstd) (Values.Zstd.Delta.read_wire readback) member

theorem replacement_aligned {limits : Values.Zstd.Replacement.Limits} {input : KBytes}
    {trace : Values.Zstd.Replacement.Trace} (readback : Values.Zstd.Replacement.read limits input = .ok trace)
    {batch : Values.Batch} (member : batch ∈ trace.events.filterMap replacementRecord) :
    Aligned trace.fields batch :=
  compressed_replacement_aligned (zstd_checks_layout limits.zstd)
    (Values.Zstd.Replacement.read_wire readback) member

end Zstd

/-- Public uncompressed replacement readback, including interleaved appends,
contributes exactly its completed records to the shared logical table. -/
theorem ofReplacement_collect {limits : Values.Replacement.Limits} {input : KBytes}
    {trace : Values.Replacement.Trace} (readback : Values.Replacement.read limits input = .ok trace) :
    ((ofReplacement (Values.Replacement.read limits input)).collect.map fun observed =>
      (observed.table.schema, tableRows observed.table, observed.termination)) =
      .ok (schema trace.fields, (trace.events.filterMap replacementRecord).flatMap expandedRows,
        termination (replacementFailure trace.termination)) := by
  rw [readback]
  exact ofRead_collect (·.fields) (·.events.filterMap replacementRecord)
    (replacementFailure ∘ (·.termination)) trace (fun _ => replacement_aligned readback)

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events
