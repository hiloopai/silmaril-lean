module

public import Silmaril.Dwarf.Frame.Program.Defs
public import Silmaril.Dwarf.Wire.Defs

/-! # Byte grammar for DWARF 5 Table 7.29 and DWARF 4 Figure 40 -/

@[expose] public section

namespace Silmaril.Dwarf.Frame.Grammar

/-- Operand sequences with a semantic action at the end. Later fields may
depend on earlier operands, as for length-prefixed expression blocks. -/
inductive Pattern (α : Type) where
  | result (value : α)
  | fixed (width : Nat) (next : Nat → Pattern α)
  | unsigned (next : Nat → Pattern α)
  | signed (next : Int → Pattern α)
  | bytes (size : Nat) (next : List UInt8 → Pattern α)

/-- Relational interpretation in terms of radix digits, LEB digits and
section slices. No executable reader occurs in this definition. -/
def Pattern.Matches {α : Type} (e : Wire.Endian) (p : Pattern α) (c : Wire.Cursor)
    (value : α) (rest : Wire.Cursor) : Prop :=
  match p with
  | .result v => value = v ∧ rest = c
  | .fixed n next => ∃ v mid, Wire.Field e n c v mid ∧ (next v).Matches e mid value rest
  | .unsigned next => ∃ d mid, Wire.LebField 10 c d mid ∧ d.unsigned < 2^64 ∧
      (next d.unsigned).Matches e mid value rest
  | .signed next => ∃ d mid, Wire.LebField 10 c d mid ∧ -(2^63) ≤ d.signed ∧
      d.signed < 2^63 ∧ (next d.signed).Matches e mid value rest
  | .bytes n next => ∃ slice mid, Wire.Partition c slice mid n ∧
      (next slice.bytes).Matches e mid value rest

/-- Read one operand, retaining the failing field's byte position. -/
def field {α β ε : Type} (err : Nat → Wire.Error → ε) (reader : Wire.Reader β)
    (next : β → Wire.Cursor → Except ε α) (c : Wire.Cursor) : Except ε α :=
  match reader c with
  | .error why => .error (err c.pos why)
  | .ok (v, mid) => next v mid

def Pattern.read {α ε : Type} (err : Nat → Wire.Error → ε) (e : Wire.Endian)
    (p : Pattern α) (c : Wire.Cursor) : Except ε (α × Wire.Cursor) :=
  match p with
  | .result v => .ok (v, c)
  | .fixed n k => field err (Wire.uint e n) (fun v => (k v).read err e) c
  | .unsigned k => field err Wire.uleb (fun v => (k v).read err e) c
  | .signed k => field err Wire.sleb (fun v => (k v).read err e) c
  | .bytes n k => field err (Wire.take n) (fun s => (k s.bytes).read err e) c

def block (emit : List UInt8 → Instr) : Pattern Instr :=
  .unsigned fun n => .bytes n fun bs => .result (emit bs)

/-- Primary classes carry a six-bit operand. Data offsets are scaled here.
Code advances retain their delta for the interpreter. Unknown encodings
have no production. -/
def opcode (w : Width) (factor : Int) (code : Nat) : Option (Pattern Instr) :=
  let offset (r : Nat) : Pattern Instr :=
    .unsigned fun n => .result (.edit (.column r (.offset (n * factor))))
  if code ≥ 0x100 then none
  else if code ≥ 0xc0 then some (.result (.restore (code - 0xc0)))
  else if code ≥ 0x80 then some (offset (code - 0x80))
  else if code ≥ 0x40 then some (.result (.advance (code - 0x40)))
  else match code with
  | 0x00 => some (.result (.edit .nop))
  | 0x01 => some (.fixed w.bytes fun pc => .result (.setLoc pc))
  | 0x02 => some (.fixed 1 fun d => .result (.advance d))
  | 0x03 => some (.fixed 2 fun d => .result (.advance d))
  | 0x04 => some (.fixed 4 fun d => .result (.advance d))
  | 0x05 => some (.unsigned offset)
  | 0x06 => some (.unsigned fun r => .result (.restore r))
  | 0x07 => some (.unsigned fun r => .result (.edit (.column r .undefined)))
  | 0x08 => some (.unsigned fun r => .result (.edit (.column r .sameValue)))
  | 0x09 => some (.unsigned fun r => .unsigned fun src =>
      .result (.edit (.column r (.register src))))
  | 0x0a => some (.result .rememberState)
  | 0x0b => some (.result .restoreState)
  | 0x0c => some (.unsigned fun r => .unsigned fun n => .result (.edit (.cfa (.base r n))))
  | 0x0d => some (.unsigned fun r => .result (.edit (.cfaRegister r)))
  | 0x0e => some (.unsigned fun n => .result (.edit (.cfaOffset n)))
  | 0x0f => some (block fun bs => .edit (.cfa (.expression bs)))
  | 0x10 => some (.unsigned fun r => block fun bs => .edit (.column r (.expression bs)))
  | 0x11 => some (.unsigned fun r => .signed fun n =>
      .result (.edit (.column r (.offset (n * factor)))))
  | 0x12 => some (.unsigned fun r => .signed fun n =>
      .result (.edit (.cfa (.base r (n * factor)))))
  | 0x13 => some (.signed fun n => .result (.edit (.cfaOffset (n * factor))))
  | 0x14 => some (.unsigned fun r => .unsigned fun n =>
      .result (.edit (.column r (.valOffset (n * factor)))))
  | 0x15 => some (.unsigned fun r => .signed fun n =>
      .result (.edit (.column r (.valOffset (n * factor)))))
  | 0x16 => some (.unsigned fun r => block fun bs => .edit (.column r (.valExpression bs)))
  | _ => none

/-- One instruction in the flat profile, before checking expression contents. -/
def Encodes (e : Wire.Endian) (w : Width) (factor : Int)
    (c : Wire.Cursor) (op : Instr) (rest : Wire.Cursor) : Prop :=
  ∃ code mid pattern, Wire.Field e 1 c code mid ∧ opcode w factor code = some pattern ∧
    pattern.Matches e mid op rest

end Silmaril.Dwarf.Frame.Grammar
