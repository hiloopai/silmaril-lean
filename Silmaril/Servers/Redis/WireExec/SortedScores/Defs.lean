module

public import Silmaril.Servers.Redis.WireExec.Lcs.Defs
public import Silmaril.Servers.Redis.WireHistory.SortedScores.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec.SortedScores

open Data.Lcs (Config)

abbrev Response := Lcs.Response
abbrev ActionReply := Lcs.ActionReply
abbrev FrameReply := Lcs.FrameReply
abbrev Request := Lcs.Request
abbrev Action := Lcs.Action
abbrev Decoded := Lcs.Decoded

abbrev Decodes (config : Config) :=
  WireExec.DecodesWithAt config.val.maxBulkLen (WireHistory.SortedScores.Decodes config)
abbrev decodeClient (config : Config) :=
  WireExec.decodeClientWithAt config.val.maxBulkLen WireHistory.SortedScores.decode
abbrev complete (config : Config) :=
  WireExec.completeWithAt (HandlerError := WireHistory.Lcs.HandlerError)
    config.val.maxBulkLen WireHistory.SortedScores.decode

abbrev atomic := Lcs.atomic

def wireReplay (config : Config) (sparseMaxBytes : Nat) : Data.Store → List ClientLog → (Nat → FrameReply) →
    List Nat → Data.AdmissibleHistory.Outcome Action ActionReply → Prop :=
  WireExec.wireReplayWithAt config.val.maxBulkLen WireHistory.SortedScores.decode
    (WireHistory.SortedScores.observedStep config sparseMaxBytes)

end Silmaril.Servers.Redis.WireExec.SortedScores
