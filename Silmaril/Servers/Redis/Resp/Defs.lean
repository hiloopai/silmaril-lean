module

public import Silmaril.Servers.Redis.Syntax.Defs

/-!
# Redis multibulk requests

The profile is a positive array of non-null bulk strings for an authenticated,
ordinary Redis OSS 8.12.0 client at the default bulk size limit. Counts are
bounded by `INT_MAX` (32 bits) and payloads by 512 MiB. The nonnegative syntax
of `string2ll` permits a lone ASCII zero or a nonzero ASCII digit followed by
ASCII digits. Both caps are below the signed 64-bit overflow bound.
[Request reader](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3401-L3618)
[Decimal conversion](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L477-L552)
[Bulk configuration](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/config.c#L4385)

The grammar requires literal CRLF at each delimiter. At these positions the
pinned C reader finds CR and skips a byte in headers, and skips two bytes after
a bulk payload. The grammar covers command-bearing frames, omitting the
server's no-command handling of nonpositive counts and its inline protocol.
The pure reader checks the available bytes immediately. Its result describes
this grammar, abstracting from Redis's query-buffer limits, authentication
gates, receive state, and error/close timing.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Resp

def maxArgumentCount : Nat := 2147483647
def maxBulkLength : Nat := 512 * 1024 * 1024

namespace Grammar

def crlf : Bytes := [0x0d, 0x0a]

def isDigit (byte : UInt8) : Bool := 0x30 ≤ byte && byte ≤ 0x39

def decimalValue (digits : Bytes) : Nat :=
  digits.foldl (fun n byte => 10 * n + (byte.toNat - 0x30)) 0

/-- A nonempty sequence of ASCII digits with no redundant leading zero. -/
def Decimal (digits : Bytes) (value : Nat) : Prop :=
  digits ≠ [] ∧ (digits.head? = some 0x30 → digits.length = 1) ∧
    (∀ byte ∈ digits, isDigit byte = true) ∧ value = decimalValue digits

def LengthLine (lower upper : Nat) (wire : Bytes) (length : Nat) : Prop :=
  ∃ digits, wire = digits ++ crlf ∧ Decimal digits length ∧ lower ≤ length ∧ length ≤ upper

/-- The declared length counts payload octets, including any embedded CRLF. -/
def BulkAt (maxBulkLen : Nat) (wire payload : Bytes) : Prop :=
  ∃ line, LengthLine 0 maxBulkLen line payload.length ∧
    wire = [0x24] ++ line ++ payload ++ crlf

abbrev Bulk := BulkAt maxBulkLength

inductive BulksAt (maxBulkLen : Nat) : Bytes → List Bytes → Prop where
  | nil : BulksAt maxBulkLen [] []
  | cons {first rest : Bytes} {arg : Bytes} {args : List Bytes} :
      BulkAt maxBulkLen first arg → BulksAt maxBulkLen rest args → BulksAt maxBulkLen (first ++ rest) (arg :: args)

abbrev Bulks := BulksAt maxBulkLength
abbrev Bulks.nil := @BulksAt.nil maxBulkLength
abbrev Bulks.cons := @BulksAt.cons maxBulkLength

end Grammar

/-- Exactly one multibulk frame yielding the byte arguments. -/
def FrameAt (maxBulkLen : Nat) (wire : Bytes) (argv : List Bytes) : Prop :=
  ∃ line body, Grammar.LengthLine 1 maxArgumentCount line argv.length ∧
    Grammar.BulksAt maxBulkLen body argv ∧ wire = [0x2a] ++ line ++ body

abbrev Frame := FrameAt maxBulkLength

/-- Frame the bytes first, then apply the typed command grammar to its arguments. -/
def Request (wire : Bytes) (command : Command) : Prop :=
  ∃ argv, Frame wire argv ∧ Syntax.Parses argv command

inductive FramingError where
  /-- The input ended while the reader still expected bytes. -/
  | incomplete
  /-- The reader encountered an unexpected byte, noncanonical decimal, or out-of-range length. -/
  | invalid
  deriving DecidableEq, Repr

namespace Internal

def readLiteral : Bytes → Bytes → Except FramingError Bytes
  | [], bytes => .ok bytes
  | _ :: _, [] => .error .incomplete
  | expected :: more, byte :: rest =>
    if expected = byte then readLiteral more rest else .error .invalid

def readLength (lower upper : Nat) (bytes : Bytes) : Except FramingError (Nat × Bytes) := do
  let digits := bytes.takeWhile Grammar.isDigit
  if digits = [] then
    if bytes = [] then .error .incomplete else .error .invalid
  else if digits.head? = some 0x30 ∧ digits.length ≠ 1 then
    .error .invalid
  else
    let length := Grammar.decimalValue digits
    if lower ≤ length ∧ length ≤ upper then
      let rest ← readLiteral Grammar.crlf (bytes.dropWhile Grammar.isDigit)
      return (length, rest)
    else
      .error .invalid

def readBulkAt (maxBulkLen : Nat) (bytes : Bytes) : Except FramingError (Bytes × Bytes) := do
  let header ← readLiteral [0x24] bytes
  let (length, payload) ← readLength 0 maxBulkLen header
  let rest ← readLiteral Grammar.crlf (payload.drop length)
  return (payload.take length, rest)

abbrev readBulk := readBulkAt maxBulkLength

def readBulksAt (maxBulkLen : Nat) : Nat → Bytes → List Bytes → Except FramingError (List Bytes × Bytes)
  | 0, bytes, args => .ok (args.reverse, bytes)
  | count + 1, bytes, args => do
    let (arg, rest) ← readBulkAt maxBulkLen bytes
    readBulksAt maxBulkLen count rest (arg :: args)

abbrev readBulks := readBulksAt maxBulkLength

end Internal

/-- Read one frame and return the unconsumed suffix, which may contain further requests. -/
def readFrameAt (maxBulkLen : Nat) (bytes : Bytes) : Except FramingError (List Bytes × Bytes) := do
  let header ← Internal.readLiteral [0x2a] bytes
  let (count, rest) ← Internal.readLength 1 maxArgumentCount header
  Internal.readBulksAt maxBulkLen count rest []

abbrev readFrame := readFrameAt maxBulkLength

/-- Option-valued entry point for callers that combine both kinds of framing failure. -/
def parseFrame? (bytes : Bytes) : Option (List Bytes × Bytes) :=
  (readFrame bytes).toOption

inductive Error where
  | malformedFrame
  | trailingBytes
  | command (error : Syntax.Error)
  deriving DecidableEq, Repr

/-- Parse one complete frame, then interpret its byte arguments as a command. -/
def parseRequest (bytes : Bytes) : Except Error Command :=
  match parseFrame? bytes with
  | none => .error .malformedFrame
  | some (argv, []) => (Syntax.parse argv).mapError .command
  | some (_, _ :: _) => .error .trailingBytes

end Silmaril.Servers.Redis.Resp

end
