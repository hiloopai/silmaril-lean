module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Defs

/-! Bounded typed V5 streams with per-buffer Lz4 and dictionary generation changes. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Replacement

structure Limits where
  lz4 : Lz4.Linked.Limits := {}
  updates : Nat := 4096
  decodedEntries : Nat := 1024 * 1024
  /-- Highest generation number per ID. Generation zero is the initial full base. -/
  generations : Nat := 4096
  deriving Repr

abbrev Error := Compressed.Replacement.Error Lz4.Linked.Error
abbrev Termination := Compressed.Replacement.Termination Lz4.Linked.Error
abbrev Trace := Compressed.Replacement.Trace Lz4.Linked.Error

namespace Internal

def lifecycle (limits : Limits) : Values.Replacement.Limits :=
  ⟨limits.lz4.typed, limits.updates, limits.decodedEntries, limits.generations⟩

/-- Each name span fits inside metadata. The shared scanner retains the
existing LZ4 metadata and field bounds. -/
def schema (ipc : Arrow.Limits) :=
  BodyCompression.readMixedValueReplacementSchema (ipc.fields * ipc.metadataBytes) ipc

abbrev profile (limits : Limits) :
    Compressed.Replacement.Profile Lz4.Linked.Internal.State BodyCompression.Lz4Frame.Multi.Expanded Lz4.Linked.Error
      Lz4.Linked.Termination (Nat × BodyCompression.Lz4Frame.Multi.Quota) where
  codec := Lz4.Linked.Delta.Internal.codec limits.lz4
  lifecycle := lifecycle limits
  schema := schema
  streamError := fun
    | .typed (.stream cause) => some cause
    | _ => none

abbrev State := Compressed.Replacement.Internal.State (Nat × BodyCompression.Lz4Frame.Multi.Quota)

end Internal

/-- Load all full bases, then use the active generation at each record.
Full updates require DICTIONARY_REPLACEMENT. Appends can be interleaved. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace :=
  Compressed.Replacement.read (Internal.profile limits) input

abbrev EventWire (limits : Limits) :=
  Compressed.Replacement.EventWire (Internal.profile limits) (Lz4.Linked.Internal.spec limits.lz4)
abbrev TailWire (limits : Limits) :=
  Compressed.Replacement.TailWire (Internal.profile limits) (Lz4.Linked.Internal.spec limits.lz4)
abbrev EndAt (limits : Limits) := Compressed.Replacement.EndAt (Internal.profile limits)
abbrev AfterBasesWire (limits : Limits) :=
  Compressed.Replacement.AfterBasesWire (Internal.profile limits) (Lz4.Linked.Internal.spec limits.lz4)
abbrev TraceWire (limits : Limits) :=
  Compressed.Replacement.TraceWire (Internal.profile limits) (Lz4.Linked.Internal.spec limits.lz4)

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Replacement
