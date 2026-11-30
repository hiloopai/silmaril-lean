module

public import Silmaril.Servers.Redis.Syntax.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Resp

namespace Internal

def crlf : Bytes → Option Bytes
  | 0x0d :: 0x0a :: rest => some rest
  | _ => none

def isDigit (byte : UInt8) : Bool := 0x30 ≤ byte && byte ≤ 0x39

/-- Read a canonical nonnegative ASCII decimal followed by CRLF. -/
def lengthLine? (bytes : Bytes) : Option (Nat × Bytes) := do
  let (digits, tail) := bytes.span isDigit
  match digits with
  | [] | 0x30 :: _ :: _ => none
  | _ =>
    let rest ← crlf tail
    let length := digits.foldl (fun n byte => 10 * n + (byte.toNat - 0x30)) 0
    return (length, rest)

def bulk? : Bytes → Option (Bytes × Bytes)
  | 0x24 :: header => do
    let (length, payload) ← lengthLine? header
    let rest ← crlf (payload.drop length)
    return (payload.take length, rest)
  | _ => none

def bulks? : Nat → Bytes → List Bytes → Option (List Bytes × Bytes)
  | 0, bytes, args => some (args.reverse, bytes)
  | count + 1, bytes, args => do
    let (arg, rest) ← bulk? bytes
    bulks? count rest (arg :: args)

end Internal

/-- Read a positive array of non-null bulk strings, returning any unconsumed suffix. -/
def parseFrame? : Bytes → Option (List Bytes × Bytes)
  | 0x2a :: header => do
    let (count, rest) ← Internal.lengthLine? header
    if count = 0 then none else Internal.bulks? count rest []
  | _ => none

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
