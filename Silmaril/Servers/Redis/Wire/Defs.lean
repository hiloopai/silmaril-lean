module

public import Silmaril.Servers.Redis.Resp.Defs

/-!
# Redis OSS 8.12.0 request framing at a fresh request boundary

Inline input uses the C-locale byte classes of `sdssplitargs`. The profile
admits non-NUL ASCII before the first LF, with at most 64 KiB before that LF
(including any CR). LF ends the line and one immediately preceding CR is
removed. The cap keeps every unterminated prefix within Redis's receive limit.
The suffix after LF is arbitrary, and quoted escapes can produce any octet.

A successful read returns one argv and the untouched suffix. Empty and
whitespace-only lines consume a frame with no command (empty argv). A quoted
empty argument is an element of argv. Callers skip empty argv before command
interpretation. The receiver waits for LF before checking quote syntax. Raw NUL,
high-bit input octets and overlong lines are outside the inline profile and are
rejected by the pure reader.

The dispatcher models an authenticated ordinary client at a fresh request
boundary (`reqtype = 0`), using the complete buffered prefix on retry. It uses
the existing strict positive-multibulk profile when the first octet is '*'.
Pending commands, in-place resumption, authentication gates, query-buffer
limits, replication keepalives, ingress statistics, and socket timing and
errors are outside this boundary. Command lookup starts at the existing argv
boundary.

[Inline framing](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3243-L3350)
[Quoted arguments](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/sds.c#L1016-L1171)
[Receive limit](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.h#L210)
[Dispatch and empty argv](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3875-L3975)
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Wire

namespace Inline

def maxPrefixLength : Nat := 64 * 1024

namespace Grammar

def isLineByte (byte : UInt8) : Bool :=
  byte != 0 && byte != 0x0a && byte < 0x80

def LinePrefix (bytes : Bytes) : Prop :=
  bytes.length ≤ maxPrefixLength ∧ ∀ byte ∈ bytes, isLineByte byte = true

def stripCR (bytes : Bytes) : Bytes :=
  if bytes.getLast? = some 0x0d then bytes.dropLast else bytes

/-- C-locale whitespace between arguments and following a closing quote. -/
def isSpace (byte : UInt8) : Bool := byte == 0x20 || (0x09 ≤ byte && byte ≤ 0x0d)

/-- The separators in the bare-token branch of `sdssplitargs`. -/
def isBareSeparator (byte : UInt8) : Bool :=
  byte == 0x20 || byte == 0x09 || byte == 0x0a || byte == 0x0d

def hexDigit? (byte : UInt8) : Option UInt8 :=
  if 0x30 ≤ byte && byte ≤ 0x39 then some (byte - 0x30)
  else if 0x61 ≤ byte && byte ≤ 0x66 then some (byte - 0x61 + 10)
  else if 0x41 ≤ byte && byte ≤ 0x46 then some (byte - 0x41 + 10)
  else none

def hexEscape? : Bytes → Option UInt8
  | x :: hi :: lo :: _ =>
    if x == 0x78 then do
      let high ← hexDigit? hi
      let low ← hexDigit? lo
      return 16 * high + low
    else none
  | _ => none

def escape (byte : UInt8) : UInt8 :=
  match byte.toNat with
  | 0x6e => 0x0a -- n
  | 0x72 => 0x0d -- r
  | 0x74 => 0x09 -- t
  | 0x62 => 0x08 -- b
  | 0x61 => 0x07 -- a
  | _ => byte

inductive Mode where
  | between | bare | single | double
  deriving DecidableEq

inductive Action where
  | advance (next : Mode)
  | emit (next : Mode) (value : UInt8) (skip : Nat := 0)
  | finish
  | reject

def closeQuote (tail : Bytes) : Action :=
  if tail.head?.all isSpace then .finish else .reject

/-- Lexical productions for the current mode. `skip` counts additional octets in an escape. -/
def action (mode : Mode) (byte : UInt8) (tail : Bytes) : Action :=
  match mode with
  | .between | .bare =>
    if mode = .between ∧ isSpace byte then .advance .between
    else if byte == 0x27 then .advance .single
    else if byte == 0x22 then .advance .double
    else if isBareSeparator byte then .finish
    else .emit .bare byte
  | .single =>
    if byte == 0x5c && tail.head? == some 0x27 then .emit .single 0x27 1
    else if byte == 0x27 then closeQuote tail else .emit .single byte
  | .double =>
    if byte == 0x5c then
      match hexEscape? tail with
      | some value => .emit .double value 3
      | none =>
        match tail with
        | next :: _ => .emit .double (escape next) 1
        | [] => .reject
    else if byte == 0x22 then closeQuote tail else .emit .double byte

/-- Productions from a mode, remaining input and the bytes already decoded in the
current argument, to the remaining arguments in order. -/
inductive Arguments : Mode → Bytes → Bytes → List Bytes → Prop where
  | endBetween : Arguments .between [] [] []
  | endBare {arg : Bytes} : Arguments .bare [] arg [arg]
  | advance {mode next : Mode} {byte : UInt8} {tail arg : Bytes} {argv : List Bytes} :
      action mode byte tail = .advance next →
      Arguments next tail arg argv → Arguments mode (byte :: tail) arg argv
  | emit {mode next : Mode} {byte value : UInt8} {skip : Nat} {tail arg : Bytes}
      {argv : List Bytes} : action mode byte tail = .emit next value skip →
      Arguments next (tail.drop skip) (arg ++ [value]) argv →
      Arguments mode (byte :: tail) arg argv
  | finish {mode : Mode} {byte : UInt8} {tail arg : Bytes} {argv : List Bytes} :
      action mode byte tail = .finish →
      Arguments .between tail [] argv → Arguments mode (byte :: tail) arg (arg :: argv)

end Grammar

/-- Exactly one inline frame, with raw line bytes distinct from decoded argv bytes. -/
def Frame (wire : Bytes) (argv : List Bytes) : Prop :=
  ∃ line, Grammar.LinePrefix line ∧ Grammar.Arguments .between (Grammar.stripCR line) [] argv ∧
    wire = line ++ [0x0a]

namespace Internal

open Grammar

def splitArgs (mode : Mode) (bytes arg : Bytes) (args : List Bytes) : Option (List Bytes) :=
  match bytes with
  | [] =>
    match mode with
    | .between => if arg = [] then some args.reverse else none
    | .bare => some (arg.reverse :: args).reverse
    | .single | .double => none
  | byte :: tail =>
    match action mode byte tail with
    | .advance next => splitArgs next tail arg args
    | .emit next value skip => splitArgs next (tail.drop skip) (value :: arg) args
    | .finish => splitArgs .between tail [] (arg.reverse :: args)
    | .reject => none
termination_by bytes.length
decreasing_by all_goals simp [List.length_drop] <;> omega

end Internal

/-- Read through the first LF, then decode the arguments of that line alone. -/
def readFrame (bytes : Bytes) : Except Resp.FramingError (List Bytes × Bytes) :=
  let line := bytes.takeWhile Grammar.isLineByte
  if line.length > maxPrefixLength then .error .invalid
  else
    match bytes.dropWhile Grammar.isLineByte with
    | [] => .error .incomplete
    | byte :: suffix =>
      if byte = 0x0a then
        match Internal.splitArgs .between (Grammar.stripCR line) [] [] with
        | some argv => .ok (argv, suffix)
        | none => .error .invalid
      else .error .invalid

end Inline

/-- A complete frame selected by the first byte at a fresh request boundary. -/
def FrameAt (maxBulkLen : Nat) (wire : Bytes) (argv : List Bytes) : Prop :=
  if wire.head? = some 0x2a then Resp.FrameAt maxBulkLen wire argv else Inline.Frame wire argv

abbrev Frame := FrameAt Resp.maxBulkLength

/-- Read one frame and return its argv and the bytes at the next request boundary. -/
def readFrameAt (maxBulkLen : Nat) (bytes : Bytes) : Except Resp.FramingError (List Bytes × Bytes) :=
  if bytes.head? = some 0x2a then Resp.readFrameAt maxBulkLen bytes else Inline.readFrame bytes

abbrev readFrame := readFrameAt Resp.maxBulkLength

end Silmaril.Servers.Redis.Wire

end
