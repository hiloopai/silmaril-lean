module

public import Silmaril.Servers.Redis.LcsArgv.Defs
public import Silmaril.Servers.Redis.WireHistory.HyperLogLog.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory.Lcs

open Data.AdmissibleHistory (Outcome)
open Data.Lcs (Config)

abbrev Request := Sum HyperLogLog.Request Data.Lcs.Command
abbrev Error := Sum HyperLogLog.Error LcsArgv.Error
abbrev HandlerError := Sum PackedBitfields.HandlerError Data.Lcs.Error
abbrev Response := Except HandlerError Data.Reply

def decode : List Bytes → Except Error Request :=
  routeWith HyperLogLog.decode LcsArgv.decode Sum.inl Sum.inr

inductive Parses : List Bytes → Request → Prop where
  | inherited {argv request} : HyperLogLog.Parses argv request → Parses argv (.inl request)
  | lcs {argv request} : LcsArgv.Parses argv request → Parses argv (.inr request)

abbrev decodeFrame (config : Config) := decodeFrameWithAt config.val.maxBulkLen decode
abbrev decodeLog (config : Config) := decodeLogWithAt config.val.maxBulkLen decode
abbrev Decodes (config : Config) := DecodesWithAt config.val.maxBulkLen Parses
abbrev complete (config : Config) := completeWithAt (Resp := Response) config.val.maxBulkLen decode

def rangeReply (range : Data.Lcs.Range) : Data.Reply :=
  .array [.integer range.first, .integer range.last]

def matchReply (span : Data.Lcs.Match) : Data.Reply :=
  let bounds := [rangeReply span.left, rangeReply span.right]
  .array (match span.length with
    | none => bounds
    | some width => bounds ++ [.integer width])

/-- The RESP2 logical reply shape. The named fields, ordered spans, optional
widths and full length are all carried by the existing bulk, array and integer
constructors. This function produces a logical reply. -/
def reply : Data.Lcs.Reply → Data.Reply
  | .bulk bytes => .bulk bytes
  | .integer length => .integer length
  | .index spans length =>
    .array [.bulk (ListArgv.ascii "matches"), .array (spans.map matchReply),
      .bulk (ListArgv.ascii "len"), .integer length]

def response (result : Data.Lcs.Response) : Response :=
  (result.map reply).mapError Sum.inr

def lcsStep (config : Config) (store : Data.Store) (request : Data.Lcs.Command) :
    Response × Data.Store :=
  let (result, next) := Data.Lcs.step config store request
  (response result, next)

def observedStep (config : Config) (sparseMaxBytes : Nat) :
    State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic
    (Data.ResponseAdapter.atomic Sum.inl (HyperLogLog.observedStep config.val sparseMaxBytes))
    (State.Atomic.ofFun (lcsStep config))

def atomic (config : Config) (sparseMaxBytes : Nat) : State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic
    (Data.ResponseAdapter.atomic Sum.inl (HyperLogLog.atomic config.val sparseMaxBytes))
    (State.Atomic.ofFun (lcsStep config))

def wireReplay (config : Config) (sparseMaxBytes : Nat) : Data.Store → List ClientLog →
    (Nat → Response) → List Nat → Outcome Request Response → Prop :=
  wireReplayWithAt config.val.maxBulkLen decode (observedStep config sparseMaxBytes)

end Silmaril.Servers.Redis.WireHistory.Lcs
