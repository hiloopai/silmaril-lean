module

public import Silmaril.Dwarf.Frame.Grammar.Defs

/-! # Static checks for straight-line, scalar call-frame expressions -/

@[expose] public section
namespace Silmaril.Dwarf.Frame.Expression

open Grammar (Pattern)

/-- DWARF 5 §6.4.2. Includes the DWARF 4 prohibitions. Test at operator
boundaries only, never inside an operand. -/
def forbidden : List Nat :=
  [0x97, 0x98, 0x99, 0x9a, 0x9c, 0xa1, 0xa2, 0xa4, 0xa5, 0xa6, 0xa8, 0xa9]

/-- Positions are relative to the first byte of the expression. -/
inductive Fault where
  | forbiddenOp (pos opcode : Nat)
  | unsupportedOp (pos opcode : Nat)
  | wire (pos : Nat) (cause : Wire.Error)
  | badStack (pos : Nat)
  | unsupportedLoad (pos size : Nat)
  | empty | tooLong
  deriving DecidableEq, Repr

/-- Minimum number of available operands and change to the stack height. -/
structure Effect where
  needs : Nat
  pop : Nat
  push : Nat
  loadBytes : Option Nat := none

/-- Closed scalar profile. These productions check operand spans and stack
effects only. Location remains responsible for value semantics. -/
def operator (w : Width) (code : Nat) : Option (Pattern Effect) :=
  let push : Effect := ⟨0, 0, 1, none⟩
  let top : Effect := ⟨1, 0, 0, none⟩
  if 0x08 ≤ code ∧ code ≤ 0x0f then
    some (.fixed (2 ^ ((code - 8) / 2)) fun _ => .result push)
  else if 0x30 ≤ code ∧ code ≤ 0x4f then some (.result push)
  else if 0x70 ≤ code ∧ code ≤ 0x8f then some (.signed fun _ => .result push)
  else match code with
  | 0x03 => some (.fixed w.bytes fun _ => .result push)
  | 0x06 => some (.result top)
  | 0x10 => some (.unsigned fun _ => .result push)
  | 0x11 => some (.signed fun _ => .result push)
  | 0x12 => some (.result ⟨1, 0, 1, none⟩)
  | 0x13 => some (.result ⟨1, 1, 0, none⟩)
  | 0x14 => some (.result ⟨2, 0, 1, none⟩)
  | 0x15 => some (.fixed 1 fun index => .result ⟨index + 1, 0, 1, none⟩)
  | 0x16 => some (.result ⟨2, 0, 0, none⟩)
  | 0x17 => some (.result ⟨3, 0, 0, none⟩)
  | 0x1a | 0x1c | 0x1e | 0x21 | 0x22 | 0x24 | 0x25 | 0x27
  | 0x29 | 0x2a | 0x2b | 0x2c | 0x2d | 0x2e => some (.result ⟨2, 1, 0, none⟩)
  | 0x23 => some (.unsigned fun _ => .result top)
  | 0x92 => some (.unsigned fun _ => .signed fun _ => .result push)
  | 0x94 => some (.fixed 1 fun n => .result { top with loadBytes := some n })
  | 0x96 => some (.result ⟨0, 0, 0, none⟩)
  | _ => none

/-- The grammar forbids context-dependent operators and requires a usable
top result. A register expression starts at height one, a CFA expression at zero. -/
inductive Safe (e : Wire.Endian) (w : Width) : Wire.Cursor → Nat → Prop where
  | done {c : Wire.Cursor} {depth : Nat} (endPos : c.pos = c.limit) (result : 0 < depth) :
      Safe e w c depth
  | next {c mid rest : Wire.Cursor} {code depth : Nat} {p : Pattern Effect} {effect : Effect}
      (head : Wire.Field e 1 c code mid) (allowed : code ∉ forbidden)
      (shape : operator w code = some p) (args : p.Matches e mid effect rest)
      (word : effect.loadBytes.getD w.bytes = w.bytes) (stack : effect.needs ≤ depth)
      (tail : Safe e w rest (depth - effect.pop + effect.push)) : Safe e w c depth

def Admitted (e : Wire.Endian) (w : Width) (depth : Nat) (bs : List UInt8) : Prop :=
  bs ≠ [] ∧ bs.length ≤ 1024 ∧ Safe e w (.ofBytes ⟨bs.toArray⟩) depth

def inspect (e : Wire.Endian) (w : Width) (fuel : Nat) (c : Wire.Cursor)
    (depth : Nat) : Except Fault Unit :=
  if c.pos = c.limit then
    if 0 < depth then .ok () else .error (.badStack c.pos)
  else match fuel with
    | 0 => .error .tooLong
    | k + 1 =>
      Grammar.field Fault.wire (Wire.uint e 1) (fun code mid =>
        if code ∈ forbidden then .error (.forbiddenOp c.pos code)
        else match operator w code with
          | none => .error (.unsupportedOp c.pos code)
          | some p =>
            (p.read Fault.wire e mid).bind fun (effect, rest) =>
              let size := effect.loadBytes.getD w.bytes
              if size ≠ w.bytes then .error (.unsupportedLoad c.pos size)
              else if effect.needs ≤ depth then inspect e w k rest (depth - effect.pop + effect.push)
              else .error (.badStack c.pos)) c

def check (e : Wire.Endian) (w : Width) (depth : Nat) (bs : List UInt8) : Except Fault Unit :=
  if bs = [] then .error .empty
  else if bs.length ≤ 1024 then inspect e w bs.length (.ofBytes ⟨bs.toArray⟩) depth
  else .error .tooLong

/-- Return the initial stack height and the expression operand, if present. -/
def operand : Instr → Option (Nat × List UInt8)
  | .edit (.cfa (.expression bs)) => some (0, bs)
  | .edit (.column _ (.expression bs)) | .edit (.column _ (.valExpression bs)) => some (1, bs)
  | _ => none

def Allowed (e : Wire.Endian) (w : Width) (op : Instr) : Prop :=
  ∀ depth bs, operand op = some (depth, bs) → Admitted e w depth bs

end Silmaril.Dwarf.Frame.Expression
