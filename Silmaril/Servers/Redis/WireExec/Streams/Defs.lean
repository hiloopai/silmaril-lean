module

public import Silmaril.Servers.Redis.WireExec.Defs
public import Silmaril.Servers.Redis.WireHistory.Streams.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec.Streams

open Data (Limits)
open Data.TypedExec (ActionReply)

abbrev Request := WireHistory.Streams.Request
abbrev Action := Data.TypedExec.Action Request
abbrev Decoded := WireExec.Decoded Request

abbrev Decodes := WireExec.DecodesWith WireHistory.Streams.Decodes
abbrev decodeClient := WireExec.decodeClientWith WireHistory.Streams.decode
abbrev complete := WireExec.completeWith (HandlerError := Data.Error) WireHistory.Streams.decode

abbrev decodeClientGenerated := WireExec.decodeClientWith WireHistory.Streams.decodeGenerated
abbrev DecodesGenerated := WireHistory.Streams.DecodesGenerated
abbrev completeGenerated := WireHistory.Streams.completeGenerated

def atomic (limits : Limits) : State.Atomic Data.Store Action ActionReply :=
  Data.TypedExec.atomicWith (WireHistory.Streams.atomic limits)

def wireReplay (limits : Limits) : Data.Store → List ClientLog → (Nat → FrameReply) →
    List Nat → Data.AdmissibleHistory.Outcome Action ActionReply → Prop :=
  WireExec.wireReplayWith WireHistory.Streams.decode (WireHistory.Streams.observedStep limits)

def wireReplayGenerated (limits : Limits) : Data.Store → List ClientLog → (Nat → FrameReply) →
    List Nat → Data.AdmissibleHistory.Outcome Action ActionReply → Prop :=
  WireExec.wireReplayWith WireHistory.Streams.decodeGenerated
    (WireHistory.Streams.observedStep limits)

end Silmaril.Servers.Redis.WireExec.Streams
