module

public import Silmaril.Formats.Arrow.BodyCompression.Stream.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Stream.Readback

public section

namespace Silmaril.Formats.Arrow.BodyCompression.Stream

/-- An opened stream refines the original modern framing, the ordered
typed RecordBatch observations and their exact terminal outcome. -/
theorem read_sound {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.BodyCompression.Stream.read_sound success

/-- Both exact EOS and an indexed refusal retain a prefix within the same
batch count and aggregate work and size budgets. -/
theorem TraceWire.bounds {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) :
    trace.records.length ≤ limits.batch.observation.ipc.batches ∧
      (totalCharge trace.records).Within (Budget.ofLimits limits.batch) := by
  obtain ⟨_, _, _, _, suffix⟩ := wire.schema
  exact Proofs.Formats.Arrow.BodyCompression.Stream.suffix_bounds suffix

end Silmaril.Formats.Arrow.BodyCompression.Stream
