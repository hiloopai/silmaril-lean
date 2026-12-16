module

public import Silmaril.Dwarf.Location.Decode.Defs

/-! # Generic-word DWARF 4/5 expression programs with byte-relative branches -/

@[expose] public section

namespace Silmaril.Dwarf.Location.Control

inductive Error where
  | decode (e : DecodeError)
  | fault (e : Fault)
  | emptyDescription | badProgram | badTarget | underflow | zeroDivisor | signedOverflow | exhausted
  deriving DecidableEq, Repr

inductive Unary where
  | add (n : Nat)
  | load (bytes : Nat)
  | neg | complement | abs

inductive Arithmetic where
  | ordinary (op : Binary)
  | div | mod | shra

inductive Action where
  | push (e : Expr .generic)
  | unary (u : Unary)
  | binary (b : Arithmetic)
  | pick (depth : Nat)
  | drop | swap | rot | nop | stackValue
  | skip (delta : Int)
  | bra (delta : Int)

/-- Byte offsets are relative to the start of this expression. -/
structure Instruction where
  pos : Nat
  next : Nat
  op : Action

structure Program where
  size : Size
  code : List Instruction
  stop : Nat

/-- Ordered nonempty instruction spans cover the block without gaps or overlap. -/
def Tiles (lo hi : Nat) : List Instruction → Prop
  | [] => lo = hi
  | i :: is => i.pos = lo ∧ lo < i.next ∧ Tiles i.next hi is

instance tilesDecidable (lo hi : Nat) (is : List Instruction) : Decidable (Tiles lo hi is) :=
  match is with
  | [] => inferInstanceAs (Decidable (lo = hi))
  | i :: rest =>
    letI := tilesDecidable i.next hi rest
    inferInstanceAs (Decidable (i.pos = lo ∧ lo < i.next ∧ Tiles i.next hi rest))

/-- A target is an instruction start or the exact end of this block. In
particular a negative displacement must not saturate to offset zero. -/
def Program.Boundary (p : Program) (target : Int) : Prop :=
  target = p.stop ∨ ∃ i ∈ p.code, target = i.pos
  deriving Decidable

def Action.displacement : Action → Option Int
  | .skip d | .bra d => some d
  | _ => none

def Action.terminal : Action → Bool
  | .stackValue => true
  | _ => false

def Program.Legal (p : Program) (i : Instruction) : Prop :=
  (i.op.terminal = true → i.next = p.stop) ∧
    ∀ d ∈ i.op.displacement.toList,
      i.next = i.pos + 3 ∧ -32768 ≤ d ∧ d < 32768 ∧ p.Boundary ((i.next : Int) + d)
  deriving Decidable

/-- The validity check includes unreachable instructions and both sides of a branch.
Stack arity and machine observations are checked on the executed path. -/
def Program.Valid (p : Program) : Prop :=
  0 < p.stop ∧ p.stop ≤ 1024 ∧ Tiles 0 p.stop p.code ∧ ∀ i ∈ p.code, p.Legal i
  deriving Decidable

abbrev Checked := {p : Program // p.Valid}

def Program.validate (p : Program) : Except Error Checked :=
  if h : p.Valid then .ok ⟨p, h⟩ else .error .badProgram

def Program.fetch (p : Program) (ip : Nat) : Option Instruction :=
  p.code.find? (fun i => i.pos == ip)

/-- Parse the additional arithmetic and branch opcodes. Delegate the common
operand encodings and CU lookups to the released Location reader. -/
def readAction (ctx : Context) : DecodeM Action := do
  let start ← get
  let op ← fixed 1
  match op with
  | 0x19 => return .unary .abs
  | 0x1b => return .binary .div
  | 0x1d => return .binary .mod
  | 0x1f => return .unary .neg
  | 0x20 => return .unary .complement
  | 0x26 => return .binary .shra
  | 0x28 | 0x2f =>
    let d := Size.half.asSigned (← fixed 2)
    return if op == 0x28 then .bra d else .skip d
  | _ =>
    set start
    match ← readOp ctx with
    | .push (ty := .generic) e => return .push e
    | .binary b => return .binary (.ordinary b)
    | .add n => return .unary (.add n)
    | .deref n => return .unary (.load n)
    | .pick depth => return .pick depth
    | .drop => return .drop
    | .swap => return .swap
    | .rot => return .rot
    | .nop => return .nop
    | .stackValue => return .stackValue
    | _ => throw (.unsupportedOp op)

/-- Successive single-instruction reads including the offset of each consumed
span. This relation has no scan accumulator or execution fuel. -/
inductive Disassembles (ctx : Context) (origin : Nat) : Wire.Cursor → List Instruction → Prop
  | done (c : Wire.Cursor) (endPos : c.remaining = 0) : Disassembles ctx origin c []
  | more {c rest : Wire.Cursor} {op : Action} {is : List Instruction}
      (read : readAction ctx c = .ok (op, rest)) (tail : Disassembles ctx origin rest is) :
      Disassembles ctx origin c (⟨c.pos - origin, rest.pos - origin, op⟩ :: is)

/-- Decode the whole expression before execution. Use the cursor consumed by
each reader to determine the next instruction's offset. -/
def readProgram (ctx : Context) (block : Wire.Cursor) : Except Error Checked := do
  if block.remaining == 0 then throw .emptyDescription
  if block.remaining > 1024 then throw (.decode .tooLong)
  let code ← scan block.remaining block []
  Program.validate ⟨ctx.size, code, block.remaining⟩
where
  scan : Nat → Wire.Cursor → List Instruction → Except Error (List Instruction)
    | 0, c, acc => if c.remaining == 0 then .ok acc.reverse else .error .badProgram
    | n + 1, c, acc => do
      if c.remaining == 0 then return acc.reverse
      let (op, rest) ← (readAction ctx c).mapError .decode
      let i := Instruction.mk (c.pos - block.pos) (rest.pos - block.pos) op
      scan n rest (i :: acc)

def decode (ctx : Context) (bytes : List UInt8) : Except Error Checked :=
  readProgram ctx (Wire.Cursor.ofBytes ⟨bytes.toArray⟩)

end Silmaril.Dwarf.Location.Control
