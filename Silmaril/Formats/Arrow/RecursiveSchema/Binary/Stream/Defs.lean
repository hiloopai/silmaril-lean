module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Rows.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Defs

/-! Strict V5 recursive Binary streams over the shared prefix reader. -/

namespace Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream

@[expose] public section

abbrev Limits := Batch.Limits
abbrev Error := RecursiveSchema.Stream.Error Rows.Error
abbrev Cause := RecursiveSchema.Stream.Cause Rows.Error
abbrev Trace := RecursiveSchema.Stream.Trace Kind Rows.Observation Rows.Error

def observer : RecursiveSchema.Stream.Observer Kind Rows.Observation Rows.Error :=
  ⟨fun frame => (Rows.decode frame).map (·.observed), Rows.ObservationWire⟩

abbrev TraceWire := RecursiveSchema.Stream.TraceWireWith observer
abbrev FailureWire := RecursiveSchema.Stream.FailureWireWith observer
abbrev RecordWire := RecursiveSchema.Stream.RecordWireWith observer

def readTrace (limits : Limits) (input : KBytes) : Except RecursiveSchema.Error Trace :=
  RecursiveSchema.Stream.readTraceWith observer limits input

def read (limits : Limits) (input : KBytes) : Except Error Trace :=
  RecursiveSchema.Stream.readWith observer limits input

end

end Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream
