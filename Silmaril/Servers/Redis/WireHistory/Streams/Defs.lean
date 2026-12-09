module

public import Silmaril.Servers.Redis.StreamArgv.Defs
public import Silmaril.Servers.Redis.WireHistory.SortedSets.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory.Streams

open Data (Limits Response)
open Data.AdmissibleHistory (Outcome)

abbrev Request := Sum SortedSets.Request StreamArgv.Request
abbrev Error := Sum SortedSets.Error StreamArgv.Error

def decode : List Bytes → Except Error Request :=
  WireHistory.routeWith SortedSets.decode StreamArgv.decode Sum.inl Sum.inr

def decodeGenerated : List Bytes → Except Error Request :=
  WireHistory.routeWith SortedSets.decode StreamArgv.decodeWithGenerated Sum.inl Sum.inr

inductive Parses : List Bytes → Request → Prop where
  | inherited {argv request} : SortedSets.Parses argv request → Parses argv (.inl request)
  | stream {argv request} : StreamArgv.Parses argv request → Parses argv (.inr request)

inductive GeneratedParses : List Bytes → Request → Prop where
  | inherited {argv request} : SortedSets.Parses argv request → GeneratedParses argv (.inl request)
  | stream {argv request} : StreamArgv.Parses argv request → GeneratedParses argv (.inr request)
  | generated {argv request} : StreamArgv.Generated.Spec argv request →
      GeneratedParses (ListArgv.ascii "XADD" :: argv) (.inr request)

abbrev decodeFrame := WireHistory.decodeFrameWith decode
abbrev decodeLog := WireHistory.decodeLogWith decode
abbrev Decodes := WireHistory.DecodesWith Parses
abbrev complete := WireHistory.completeWith (Resp := Response) decode

abbrev decodeFrameGenerated := WireHistory.decodeFrameWith decodeGenerated
abbrev decodeLogGenerated := WireHistory.decodeLogWith decodeGenerated
abbrev DecodesGenerated := WireHistory.DecodesWith GeneratedParses
abbrev completeGenerated := WireHistory.completeWith (Resp := Response) decodeGenerated

def observedStep (limits : Limits) : State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic (SortedSets.observedStep limits) (State.Atomic.ofFun StreamArgv.Request.step)

def atomic (limits : Limits) : State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic (SortedSets.atomic limits) (State.Atomic.ofFun StreamArgv.Request.step)

def wireReplay (limits : Limits) : Data.Store → List WireHistory.ClientLog →
    (Nat → Response) → List Nat → Outcome Request Response → Prop :=
  WireHistory.wireReplayWith decode (observedStep limits)

def wireReplayGenerated (limits : Limits) : Data.Store → List WireHistory.ClientLog →
    (Nat → Response) → List Nat → Outcome Request Response → Prop :=
  WireHistory.wireReplayWith decodeGenerated (observedStep limits)

end Silmaril.Servers.Redis.WireHistory.Streams
