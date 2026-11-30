module

public import Silmaril.Servers.Redis.WireExec.Defs
public import Silmaril.Servers.Redis.WireHistory.Lcs.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec.Lcs

open Data.Lcs (Config)

abbrev Response := WireHistory.Lcs.Response
abbrev ActionReply := Data.TypedExec.ActionReply Response
abbrev FrameReply := WireExec.FrameReply WireHistory.Lcs.HandlerError

abbrev Request := WireHistory.Lcs.Request
abbrev Action := Data.TypedExec.Action Request
abbrev Decoded := WireExec.Decoded Request

abbrev Decodes (config : Config) :=
  WireExec.DecodesWithAt config.val.maxBulkLen (WireHistory.Lcs.Decodes config)
abbrev decodeClient (config : Config) :=
  WireExec.decodeClientWithAt config.val.maxBulkLen WireHistory.Lcs.decode
/-- Validate the recorded frames and reply shape. Replay also requires a legal
handler transition at each scheduled slot. -/
abbrev complete (config : Config) :=
  WireExec.completeWithAt (HandlerError := WireHistory.Lcs.HandlerError)
    config.val.maxBulkLen WireHistory.Lcs.decode

def atomic (config : Config) (sparseMaxBytes : Nat) : State.Atomic Data.Store Action ActionReply :=
  Data.TypedExec.atomicWith (WireHistory.Lcs.atomic config sparseMaxBytes)

def wireReplay (config : Config) (sparseMaxBytes : Nat) : Data.Store → List ClientLog → (Nat → FrameReply) →
    List Nat → Data.AdmissibleHistory.Outcome Action ActionReply → Prop :=
  WireExec.wireReplayWithAt config.val.maxBulkLen WireHistory.Lcs.decode
    (WireHistory.Lcs.observedStep config sparseMaxBytes)

end Silmaril.Servers.Redis.WireExec.Lcs
