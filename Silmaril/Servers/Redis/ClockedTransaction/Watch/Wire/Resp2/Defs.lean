module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Defs

/-!
# RESP2 observations for the admitted WATCH tape

The reply projection uses the already computed typed transition. It emits the
pinned RESP2 status and error lines, null array and EXEC array framing. The
admitted scalar handler results use the corresponding bulk, null and integer
forms. Replies outside that scalar profile fail explicitly. The raw argv is
used for the pinned absent command's diagnostic. An EXEC expiry error gets
the command name from its queued origin.

[EXEC replies and WATCH error](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L101-L169)
[Unknown name and command arity](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4648-L4678)
[Formatted errors](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L879-L918)
-/

@[expose] public section

namespace Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Resp2

open Data (Limits)
open ListArgv (ascii)
open ClockedSession.Wire (Schedule)

inductive Exclusion where
  | replay (reason : Wire.Exclusion)
  | missingReply
  | outsideReplyProfile
  | differentReplies
  deriving DecidableEq, Repr

def line (body : Bytes) : Bytes := body ++ Resp.Grammar.crlf

def status (text : String) : Bytes := line (ascii "+" ++ ascii text)
def err (text : String) : Bytes := line (ascii "-ERR " ++ ascii text)
def digits (value : Nat) : Bytes :=
  (Nat.toDigits 10 value).map fun digit => UInt8.ofNat digit.toNat

def count (marker : String) (length : Nat) : Bytes := line (ascii marker ++ digits length)

def signed (value : Int) : Bytes :=
  if value < 0 then 0x2d :: digits value.natAbs else digits value.natAbs

def bulk (payload : Bytes) : Bytes :=
  count "$" payload.length ++ payload ++ Resp.Grammar.crlf

def lowercase (word : Bytes) : Bytes :=
  word.map fun byte => if 0x41 ≤ byte && byte ≤ 0x5a then byte + 0x20 else byte

def arityMessage (name : Bytes) : Bytes :=
  ascii "wrong number of arguments for '" ++ lowercase name ++ ascii "' command"

def arity (name : Bytes) : Bytes := line (ascii "-ERR " ++ arityMessage name)

def sanitize (text : Bytes) : Bytes :=
  text.map fun byte => if byte = 0x0d || byte = 0x0a then 0x20 else byte

def cString (bytes : Bytes) : Bytes := bytes.takeWhile (· != 0)

def unknown (argv : List Bytes) : Bytes :=
  let name := (cString (argv.head?.getD [])).take 128
  let args := argv.drop 1
  let fragment := args.foldl (fun soFar arg =>
    if soFar.length < 128 then
      soFar ++ ascii "'" ++ (cString arg).take (128 - soFar.length) ++ ascii "' "
    else soFar) []
  line (ascii "-ERR unknown command '" ++ sanitize name ++ ascii "'" ++
    if args.isEmpty then [] else ascii ", with args beginning with: " ++ sanitize fragment)

def controlName : SessionTransaction.Watch.Control → Bytes
  | .watch => ascii "watch"
  | .unwatch => ascii "unwatch"

def rejection (argv : List Bytes) : Rejection → Bytes
  | .wrongArity control => arity (controlName control)
  | .transaction (.dataWrongArity name) => arity name
  | .transaction (.session .selectWrongArity) => arity (ascii "select")
  | .transaction (.session .echoWrongArity) => arity (ascii "echo")
  | .transaction (.session (.transaction .unknownCommand)) => unknown argv
  | .transaction (.session (.transaction (.wrongArity command))) =>
    arity (match command with
      | .multi => ascii "multi"
      | .exec => ascii "exec"
      | .discard => ascii "discard"
      | .core name => name.token)

def dispatchError (argv : List Bytes) : Transaction.Dispatch.Error Rejection → Bytes
  | .rejected reason => rejection argv reason
  | .nestedMulti => err "MULTI calls can not be nested"
  | .execWithoutMulti => err "EXEC without MULTI"
  | .discardWithoutMulti => err "DISCARD without MULTI"
  | .execAbort .previousErrors => line (ascii "-EXECABORT Transaction discarded because of previous errors.")
  | .execAbort .wrongArity =>
    line (ascii "-EXECABORT Transaction discarded because of: " ++ arityMessage (ascii "exec"))

def integerError : Bytes := err "value is not an integer or out of range"

def dataReply (commandName : Bytes) : Data.ClockedStore.Response → Except Exclusion Bytes
  | .ok .ok => .ok (status "OK")
  | .ok .null => .ok (line (ascii "$-1"))
  | .ok (.bulk bytes) => .ok (bulk bytes)
  | .ok (.integer value) => .ok (line (ascii ":" ++ signed value))
  | .error .integerOutOfRange | .error (.data .integerOutOfRange) | .error (.data .invalidInteger) =>
    .ok integerError
  | .error (.data .wrongType) => .ok (line (ascii "-WRONGTYPE Operation against a key holding the wrong kind of value"))
  | .error (.data .offsetOutOfRange) => .ok (err "offset is out of range")
  | .error (.data .stringTooLarge) => .ok (err "string exceeds maximum allowed size (proto-max-bulk-len)")
  | .error .invalidExpireTime =>
    .ok (line (ascii "-ERR invalid expire time in '" ++ lowercase commandName ++ ascii "' command"))
  | .error (.option .nxConflict) => .ok (err "NX and XX, GT or LT options at the same time are not compatible")
  | .error (.option .comparisonConflict) => .ok (err "GT and LT options at the same time are not compatible")
  | .error (.option (.unsupported optionBytes)) =>
    let trimmed := ((optionBytes.reverse.dropWhile fun byte => byte = 0x0d || byte = 0x0a).reverse)
    .ok (line (ascii "-ERR Unsupported option " ++ sanitize trimmed))
  | _ => .error .outsideReplyProfile

def slotReply (commandName : Bytes) : SlotReply → Except Exclusion Bytes
  | .unwatch | .handler (.session (.session .ok)) => .ok (status "OK")
  | .handler (.session (.session .pong)) => .ok (status "PONG")
  | .handler (.session (.session (.bulk payload))) => .ok (bulk payload)
  | .handler (.session (.session (.data reply))) => dataReply commandName reply
  | .handler (.session (.session (.error .databaseOutOfRange))) => .ok (err "DB index is out of range")
  | .handler (.session (.handlerError .invalidSelectInteger)) => .ok integerError
  | .handler (.session (.handlerError .selectIntegerOutOfRange)) =>
    .ok (err "value is out of range, value must between -2147483648 and 2147483647")
  | .handler (.session (.handlerError .pingWrongArity)) => .ok (arity (ascii "ping"))
  | _ => .error .outsideReplyProfile

def slotName (slot : ExecutedSlot) : Bytes :=
  match slot.origin.command with
  | .handler (.session (.session (.data (.at _ (.setExpiry setter _ _))))) => setter.token
  | _ => []

/-- Every successful EXEC has a complete slot list. Use those typed replies in
FIFO order so errors can name their original handlers. -/
def render (argv : List Bytes) (result : Result) : Except Exclusion Bytes :=
  match result.reply with
  | none => .error .missingReply
  | some .nullExec => .ok (line (ascii "*-1"))
  | some .watchInsideMulti => .ok (err "WATCH inside MULTI is not allowed")
  | some (.dispatch .ok) => .ok (status "OK")
  | some (.dispatch .queued) => .ok (status "QUEUED")
  | some (.dispatch (.error reason)) => .ok (dispatchError argv reason)
  | some (.dispatch (.immediate reply)) => slotReply (argv.head?.getD []) reply
  | some (.dispatch (.exec _)) => do
    let items ← result.slots.mapM fun slot => slotReply (slotName slot) slot.reply
    return count "*" items.length ++ items.flatten

def clientReplies (log : List Observation) (client : Nat) : Except Exclusion (List (Nat × Bytes)) :=
  (log.filterMap fun entry =>
    match entry.event with
    | .call call => if call.client = client then some (call, entry.result) else none
    | _ => none).mapM fun (call, result) => (render call.command.argv result).map (call.id, ·)

abbrev Transcript := List (Nat × List (Nat × Bytes))

def transcript (clients : List ClientLog) (log : List Observation) : Except Exclusion Transcript :=
  clients.mapM fun client => (clientReplies log client.client).map (client.client, ·)

/-- Compare a complete RESP2 observation, grouped in client-log order and
indexed by the original occurrences. Failure exposes no partial outcome. -/
def checkWire (limits : Limits) (s : ClockedSession.Server) (clients : List ClientLog)
    (schedule : Schedule) (observed : Transcript) : Except Exclusion Outcome := do
  let outcome ← (runWire limits s clients schedule).mapError .replay
  let expected ← transcript clients outcome.1
  if observed = expected then return outcome else throw .differentReplies

end Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Resp2

end
