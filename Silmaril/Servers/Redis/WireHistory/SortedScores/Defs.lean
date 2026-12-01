module

public import Silmaril.Servers.Redis.SortedSetArgv.Scores.Defs
public import Silmaril.Servers.Redis.WireHistory.Lcs.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory.SortedScores

open Data.Lcs (Config)
open Data.AdmissibleHistory (Outcome)

abbrev Request := Lcs.Request
abbrev Error := Sum Lcs.Error SortedSetArgv.Scores.Error
abbrev Response := Lcs.Response

/-- Reuse the sorted-set arm of the cumulative typed union. -/
def ofSortedSet (request : Data.SortedSets.Command) : Request :=
  .inl (.inl (.inl (.inl (.inl (.inr request)))))

/-- Carry sorted-set handler errors through the existing shared data-error arm.
Logical replies already carry the exact typed score observation. -/
def response (result : Data.Response) : Response :=
  ((result.mapError Arrays.HandlerError.inherited).mapError
    PackedBitfields.HandlerError.inherited).mapError Sum.inl

def decode : List Bytes → Except Error Request :=
  routeWith Lcs.decode SortedSetArgv.Scores.decode id ofSortedSet

inductive Parses : List Bytes → Request → Prop where
  | inherited {argv request} : Lcs.Parses argv request → Parses argv request
  | score {argv request} : SortedSetArgv.Scores.Parses argv request → Parses argv (ofSortedSet request)

abbrev decodeFrame (config : Config) := decodeFrameWithAt config.val.maxBulkLen decode
abbrev decodeLog (config : Config) := decodeLogWithAt config.val.maxBulkLen decode
abbrev Decodes (config : Config) := DecodesWithAt config.val.maxBulkLen Parses
abbrev complete (config : Config) := completeWithAt (Resp := Response) config.val.maxBulkLen decode

abbrev observedStep := Lcs.observedStep
abbrev atomic := Lcs.atomic

def wireReplay (config : Config) (sparseMaxBytes : Nat) : Data.Store → List ClientLog →
    (Nat → Response) → List Nat → Outcome Request Response → Prop :=
  wireReplayWithAt config.val.maxBulkLen decode (observedStep config sparseMaxBytes)

end Silmaril.Servers.Redis.WireHistory.SortedScores
