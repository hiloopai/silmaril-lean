module

public import Silmaril.Dwarf.Location.Observation.Defs
public import Silmaril.Dwarf.Wire.Defs

/-! # Lower straight-line DWARF bytecode to typed location descriptions -/

@[expose] public section

namespace Silmaril.Dwarf.Location

inductive Version where
  | v4 | v5
  deriving DecidableEq, Repr

/-- CU context. The type resolver must only return supported integer base types. -/
structure Context where
  version : Version
  size : Size
  addr : Nat → Option Nat := fun _ => none
  typeAt : Nat → Option IntegerType := fun _ => none

inductive DecodeError where
  | wire (error : Wire.Error)
  | unsupportedOp (opcode : Nat)
  | unsupportedEntry | unsupportedStack
  | badStack | badDescription | badType | badWidth | wrongVersion
  | noAddress (index : Nat)
  | noType (offset : Nat)
  | tooLong
  | missingBase | badRange | overlappingRanges | duplicateDefault | misplacedDefault
  | unsupportedListOp (opcode : Nat)
  | segmented | badTable | wrongSection | badIndex
  deriving DecidableEq, Repr

abbrev DecodeM := StateT Wire.Cursor (Except DecodeError)

def field {α : Type} (r : Wire.Reader α) : DecodeM α :=
  fun c => (r c).mapError DecodeError.wire

def fixed (n : Nat) : DecodeM Nat := field (Wire.uint .little n)

def unsigned : DecodeM Nat := field Wire.uleb

def signed : DecodeM Int := field Wire.sleb

def Context.indexed (ctx : Context) : DecodeM Nat := do
  let i ← unsigned
  let some a := ctx.addr i | throw (.noAddress i)
  if a ≥ ctx.size.modulus then throw .badWidth
  return a

def Context.integer (ctx : Context) (off : Nat) : DecodeM IntegerType := do
  let some ty := ctx.typeAt off | throw (.noType off)
  if off == 0 || ty.die != off then throw .badType
  return ty

/-- Distinguish pushes from operations that terminate a simple description. -/
inductive Op where
  | push {ty : Ty} (e : Expr ty)
  | binary (op : Binary)
  | add (n : Nat)
  | deref (bytes : Nat)
  | typedDeref (base : IntegerType)
  | castTo (ty : Ty) (reinterpret : Bool)
  | terminal (loc : Simple)
  | stackValue
  | piece (bits offset : Nat)
  | swap | rot | pick (index : Nat) | drop | nop

/-- In this profile entry values have exactly one register location as operand. -/
def readEntryReg : DecodeM Nat := do
  let block ← field (Wire.take (← unsigned))
  let read : DecodeM Nat := do
    let op ← fixed 1
    if op == 0x90 then return ← unsigned
    if 0x50 ≤ op && op ≤ 0x6f then return op - 0x50
    throw .unsupportedEntry
  let (r, rest) ← read.run block
  if rest.remaining != 0 then throw .unsupportedEntry
  return r

def readOp (ctx : Context) : DecodeM Op := do
  let op ← fixed 1
  if 0xa1 ≤ op && op ≤ 0xa9 && ctx.version != .v5 then throw .wrongVersion
  if 0x08 ≤ op && op ≤ 0x0f then
    let n := 2 ^ ((op - 8) / 2)
    let v ← fixed n
    let signedValue := op % 2 == 1 && v * 2 ≥ 256 ^ n
    return .push (.literal (if signedValue then Int.ofNat v - 256 ^ n else Int.ofNat v))
  if 0x30 ≤ op && op ≤ 0x4f then return .push (.literal (Int.ofNat (op - 0x30)))
  if 0x50 ≤ op && op ≤ 0x6f then return .terminal (.register (op - 0x50))
  if 0x70 ≤ op && op ≤ 0x8f then return .push (.based (op - 0x70) (← signed))
  match op with
  | 0x03 => return .push (.address (← fixed ctx.size.bytes))
  | 0x06 => return .deref ctx.size.bytes
  | 0x10 => return .push (.literal (Int.ofNat (← unsigned)))
  | 0x11 => return .push (.literal (← signed))
  | 0x12 => return .pick 0
  | 0x13 => return .drop
  | 0x14 => return .pick 1
  | 0x15 => return .pick (← fixed 1)
  | 0x16 => return .swap
  | 0x17 => return .rot
  | 0x1a => return .binary .and
  | 0x1c => return .binary .minus
  | 0x1e => return .binary .mul
  | 0x21 => return .binary .or
  | 0x22 => return .binary .plus
  | 0x23 => return .add (← unsigned)
  | 0x24 => return .binary .shl
  | 0x25 => return .binary .shr
  | 0x27 => return .binary .xor
  | 0x29 => return .binary .eq
  | 0x2a => return .binary .ge
  | 0x2b => return .binary .gt
  | 0x2c => return .binary .le
  | 0x2d => return .binary .lt
  | 0x2e => return .binary .ne
  | 0x90 => return .terminal (.register (← unsigned))
  | 0x91 => return .push (.frame (← signed))
  | 0x92 => return .push (.based (← unsigned) (← signed))
  | 0x93 => return .piece (8 * (← unsigned)) 0
  | 0x94 =>
    let n ← fixed 1
    if n == 0 || n > ctx.size.bytes then throw .badWidth
    return .deref n
  | 0x96 => return .nop
  | 0x9c => return .push .cfa
  | 0x9d => return .piece (← unsigned) (← unsigned)
  | 0x9e => return .terminal (.implicit (← field (Wire.take (← unsigned))).bytes)
  | 0x9f => return .stackValue
  | 0xa1 => return .push (.address (← ctx.indexed))
  | 0xa2 => return .push (.literal (Int.ofNat (← ctx.indexed)))
  | 0xa3 => return .push (.entry (← readEntryReg))
  | 0xa4 =>
    let b ← ctx.integer (← unsigned)
    if (← fixed 1) != b.size.bytes then throw .badWidth
    return .push (.constant b (← fixed b.size.bytes))
  | 0xa5 =>
    let r ← unsigned
    let b ← ctx.integer (← unsigned)
    if b.size.bytes > ctx.size.bytes then throw .badWidth
    return .push (.register b r)
  | 0xa6 =>
    let n ← fixed 1
    let b ← ctx.integer (← unsigned)
    if n != b.size.bytes then throw .badWidth
    return .typedDeref b
  | 0xa8 | 0xa9 =>
    let off ← unsigned
    let ty ← if off == 0 then pure Ty.generic else Ty.integer <$> ctx.integer off
    return .castTo ty (op == 0xa9)
  | _ => throw (.unsupportedOp op)

/-- A byte budget bounds term depth and the number of operations. -/
def readOps (ctx : Context) (c : Wire.Cursor) : Except DecodeError (List Op) := do
  if c.remaining > 1024 then throw .tooLong
  go c.remaining c []
where
  go : Nat → Wire.Cursor → List Op → Except DecodeError (List Op)
    | 0, cursor, acc =>
      if cursor.remaining == 0 then .ok acc.reverse else .error .badDescription
    | n + 1, cursor, acc => do
      if cursor.remaining == 0 then return acc.reverse
      let (op, rest) ← readOp ctx cursor
      go n rest (op :: acc)

inductive Item where
  | term {ty : Ty} (e : Expr ty)
  | location (s : Simple)

def finish : List Item → Except DecodeError Simple
  | [] => .ok .absent
  | [.location s] => .ok s
  | [.term (ty := .generic) e] => .ok (.memory e)
  | _ => .error .badStack

/-- No copying or discarding subterms while building a tree. This keeps evaluation
linear in the number of IR nodes and prevents erasure of failed reads. -/
def lowerStep (ctx : Context) : Op → List Item → Except DecodeError (List Item)
  | _, .location _ :: _ => .error .badDescription
  | .push e, s => .ok (.term e :: s)
  | .binary op, .term (ty := .generic) r :: .term (ty := .generic) l :: s =>
    .ok (.term (.binary op l r) :: s)
  | .add n, .term (ty := .generic) e :: s =>
    .ok (.term (.binary .plus e (.literal n)) :: s)
  | .deref n, .term (ty := .generic) e :: s => .ok (.term (.load n e) :: s)
  | .typedDeref b, .term (ty := .generic) e :: s => .ok (.term (.typedLoad b e) :: s)
  | .castTo dst false, .term e :: s => .ok (.term (.convert dst e) :: s)
  | .castTo dst true, .term (ty := src) e :: s =>
    if dst.size ctx.size == src.size ctx.size then .ok (.term (.reinterpret dst e) :: s)
    else .error .badWidth
  | .terminal loc, [] => .ok [.location loc]
  | .stackValue, [.term e] => .ok [.location (.value e)]
  | .swap, x :: y :: s => .ok (y :: x :: s)
  | .rot, x :: y :: z :: s => .ok (y :: z :: x :: s)
  | .nop, s => .ok s
  | .pick _, _ | .drop, _ => .error .unsupportedStack
  | _, _ => .error .badStack

/-- Each piece starts with a fresh stack. An unfinished trailing expression
cannot become an implicit extra piece. -/
def lower (ctx : Context) (ops : List Op) : Except DecodeError Description := do
  let mut stack := []
  let mut pieces := []
  let mut started := false
  for op in ops do
    match op with
    | .piece bits off =>
      if bits == 0 || bits > maxBits then throw .badWidth
      if started && stack.isEmpty then throw .badStack
      let loc ← finish stack
      pieces := Piece.mk loc bits off :: pieces
      stack := []
      started := false
    | _ =>
      stack ← lowerStep ctx op stack
      started := true
  if started && stack.isEmpty then throw .badStack
  if pieces.isEmpty then return .whole (← finish stack)
  if started then throw .badDescription
  if (pieces.map Piece.bits).sum > maxBits then throw .badWidth
  return .composite pieces.reverse

def readDescription (ctx : Context) (block : Wire.Cursor) : Except DecodeError Description := do
  lower ctx (← readOps ctx block)

def decodeExpression (ctx : Context) (bytes : List UInt8) : Except DecodeError Description :=
  readDescription ctx (Wire.Cursor.ofBytes ⟨bytes.toArray⟩)

end Silmaril.Dwarf.Location
