module

public meta import Silmaril.Formats.Dasl.Json.Source.Defs

/-! Elaboration hints. The emitter checks every token, separator and join in Lean. -/

public meta section

namespace Silmaril.Formats.Dasl.Json.Elab

open Source

structure Span where
  start : Nat
  stop : Nat

inductive Plan where
  | scalar (span : Span)
  | array (span : Span) (inside : Nat) (items : Array Plan)
  | object (span : Span) (inside : Nat) (members : Array (Span × Plan))

def Plan.span : Plan → Span
  | .scalar span | .array span _ _ | .object span _ _ => span

inductive Input where
  | json (root : Plan)
  | ndjson (rows : Array Plan)

/-- Bound any one local token or layout check. Container width is independent. -/
def maxFragmentBytes : Nat := 1024

def maxDepth : Nat := 256

def Span.text (span : Span) (input : ByteArray) : Except String String := do
  if span.stop - span.start > maxFragmentBytes then
    throw s!"fragment at byte {span.start} exceeds {maxFragmentBytes} bytes"
  let some value := String.fromUTF8? (input.extract span.start span.stop)
    | throw s!"invalid UTF-8 at byte {span.start}"
  return value

private def byteAt (input : ByteArray) (pos : Nat) : UInt8 := input[pos]?.getD 0

private def whiteByte (mode : Mode) (byte : UInt8) : Bool :=
  byte == 32 || byte == 9 || (mode == .json && (byte == 10 || byte == 13))

private partial def skip (input : ByteArray) (pred : UInt8 → Bool) (pos : Nat) : Nat :=
  if pos < input.size && pred (byteAt input (pos)) then skip input pred (pos + 1) else pos

private def gap (input : ByteArray) (mode : Mode) : Nat → Nat := skip input (whiteByte mode)

private partial def quoted (input : ByteArray) (pos : Nat) : Except String Nat :=
  if pos ≥ input.size then .error s!"unterminated string at byte {pos}"
  else match (byteAt input (pos)) with
    | 34 => .ok (pos + 1)
    | 92 => quoted input (pos + 2)
    | _ => quoted input (pos + 1)

private def tokenEnd (input : ByteArray) (pos : Nat) : Except String Nat := do
  if (byteAt input (pos)) == 34 then quoted input (pos + 1) else
  let stop := skip input (fun c => !(whiteByte .json c || [44, 58, 91, 93, 123, 125].contains c)) pos
  if stop == pos then throw s!"expected a JSON value at byte {pos}" else pure stop

private partial def value (input : ByteArray) (mode : Mode) (start depth : Nat) : Except String Plan := do
  if depth > maxDepth then throw s!"nesting exceeds {maxDepth} at byte {start}"
  if start ≥ input.size then throw s!"expected a JSON value at byte {start}"
  match (byteAt input (start)) with
  | 91 =>
    let inside := gap input mode (start + 1)
    if (byteAt input (inside)) == 93 then return .array ⟨start, inside + 1⟩ inside #[]
    let (items, stop) ← arrayItems inside #[]
    return .array ⟨start, stop⟩ inside items
  | 123 =>
    let inside := gap input mode (start + 1)
    if (byteAt input (inside)) == 125 then return .object ⟨start, inside + 1⟩ inside #[]
    let (members, stop) ← objectMembers inside #[]
    return .object ⟨start, stop⟩ inside members
  | _ => return .scalar ⟨start, ← tokenEnd input start⟩
where
  arrayItems (pos : Nat) (items : Array Plan) : Except String (Array Plan × Nat) := do
    let item ← value input mode pos (depth + 1)
    let next := gap input mode item.span.stop
    let items := items.push item
    match (byteAt input (next)) with
    | 93 => return (items, next + 1)
    | 44 => arrayItems (gap input mode (next + 1)) items
    | _ => throw s!"expected ',' or ']' at byte {next}"
  objectMembers (pos : Nat) (items : Array (Span × Plan)) :
      Except String (Array (Span × Plan) × Nat) := do
    if (byteAt input (pos)) != 34 then throw s!"expected a quoted key at byte {pos}"
    let stop ← quoted input (pos + 1)
    let delimiter := gap input mode stop
    if (byteAt input (delimiter)) != 58 then throw s!"expected ':' at byte {delimiter}"
    let item ← value input mode (gap input mode (delimiter + 1)) (depth + 1)
    let next := gap input mode item.span.stop
    let items := items.push (⟨pos, stop⟩, item)
    match (byteAt input (next)) with
    | 125 => return (items, next + 1)
    | 44 => objectMembers (gap input mode (next + 1)) items
    | _ => throw s!"expected ',' or '}}' at byte {next}"

private def afterBreak (input : ByteArray) (pos : Nat) : Except String Nat :=
  if (byteAt input (pos)) == 10 then .ok (pos + 1)
  else if (byteAt input (pos)) == 13 && (byteAt input (pos + 1)) == 10 then .ok (pos + 2)
  else .error s!"expected an NDJSON line break at byte {pos}"

private partial def rows (input : ByteArray) (pos : Nat) (acc : Array Plan) : Except String (Array Plan) := do
  let row ← value input .ndjson (gap input .ndjson pos) 0
  let acc := acc.push row
  let next := gap input .ndjson row.span.stop
  if next == input.size then return acc
  let next ← afterBreak input next
  if next == input.size then return acc
  rows input next acc

def scan (input : ByteArray) : Mode → Except String Input
  | .json => do
    let root ← value input .json (gap input .json 0) 0
    let stop := gap input .json root.span.stop
    if stop != input.size then throw s!"unexpected content at byte {stop}"
    return .json root
  | .ndjson =>
    if input.isEmpty then .ok (.ndjson #[]) else .ndjson <$> rows input 0 #[]

end Silmaril.Formats.Dasl.Json.Elab
